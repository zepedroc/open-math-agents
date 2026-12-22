import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1

/-!
Venkov's facet symmetry step for a centrally symmetric polytope in space with the
opposite contact and packing conditions on its facets.

The plane orthogonal to the normal gets linear coordinates. The image of a facet is a
planar convex polygon. By the contact condition its interior is covered by finitely many
point reflections of the polygon, and by the packing condition these reflections do not
overlap. The parts of the polygon inside the reflections are centrally symmetric convex
pieces which dissect it. Minkowski's argument then compares, level by level along a
direction, the total length of the top edges of the pieces with the total length of their
bottom edges: at a level strictly between the extreme ones both cover the same points up
to finitely many end points of sections, and at the two extreme levels they give the two
opposite faces of the polygon. Summing over the levels and using the symmetry of the
pieces, opposite faces of the polygon have equal lengths. A polygon with this property is
centrally symmetric. Faces whose planar image has no interior point lie on a line and are
symmetric as well.

The planar lemmas with names starting with mink (exposed faces of planar convex sets,
their coordinates and separation, and the passage from equal opposite faces to central
symmetry by removing segments) are taken from our own planar proof written for the step
wp-in-parallelohedron.R1.H1.R1.H2.R1.H1.R1.H1, which was never merged because a direct
proof of the planar case landed first. The lemmas expF_inner_eq, expF_convex,
mem_maxPts and expF_hull are taken from wp-in-parallelohedron.R1.H1.R1.H2.R1.H2.R1.H3.lean,
and hull_inner_le and face_not_interior from the reduction
wp-in-parallelohedron.R1.H1.R1.H2.R1.H2.R1.lean.
-/

open Set Module MeasureTheory Filter OMA.S_wp_in_parallelohedron
open scoped BigOperators Pointwise Topology RealInnerProductSpace

namespace OMA.FacetSym

/-! ### Planar convex sets and their exposed faces -/

private abbrev MinkPlane := EuclideanSpace ℝ (Fin 2)

private lemma mink_bound {S : Finset MinkPlane} (f : MinkPlane →ₗ[ℝ] ℝ)
    (M : ℝ) (h : ∀ x ∈ S, f x ≤ M) :
    ∀ x ∈ convexHull ℝ (S : Set MinkPlane), f x ≤ M :=
  convexHull_min h ((convex_Iic M).is_linear_preimage f.isLinear)

private lemma mink_pair {u v : MinkPlane} (hu : u ≠ 0)
    (f : MinkPlane →ₗ[ℝ] ℝ) (hfu : f u = 0) (hfv : f v ≠ 0) :
    LinearIndependent ℝ (![u, v] : Fin 2 → MinkPlane) := by
  apply linearIndependent_fin2.mpr
  refine ⟨fun h => hfv (by rw [show v = 0 from h, map_zero]), fun a h => ?_⟩
  change a • v = u at h
  have he := congrArg f h
  simp [hfu, hfv] at he
  exact hu (by simpa [he] using h.symm)

private lemma mink_coordinates (f : MinkPlane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (u : MinkPlane) (hu : u ≠ 0) (hfu : f u = 0) :
    ∃ g : MinkPlane →ₗ[ℝ] ℝ, g u = 1 ∧
      ∀ x, f x = 0 → x = g x • u := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let w : Fin 2 → MinkPlane := ![u, v]
  have hw : LinearIndependent ℝ w := mink_pair hu f hfu hv
  have hc : Fintype.card (Fin 2) = finrank ℝ MinkPlane := by
    simp [finrank_euclideanSpace]
  let b := basisOfLinearIndependentOfCardEqFinrank hw hc
  have hb : (⇑b : Fin 2 → MinkPlane) = w :=
    coe_basisOfLinearIndependentOfCardEqFinrank hw hc
  have h0 : b 0 = u := congrFun hb 0
  have h1 : b 1 = v := congrFun hb 1
  refine ⟨b.coord 0, by rw [← h0]; simp, ?_⟩
  intro x hx
  have hs : b.coord 0 x • u + b.coord 1 x • v = x := by
    simpa only [Fin.sum_univ_two, Basis.coord_apply, h0, h1] using b.sum_repr x
  have hh := congrArg f hs
  simp [hfu, hx, hv] at hh
  simpa [hh] using hs.symm

private lemma mink_exposed_pair (S : Finset MinkPlane) (hS : 1 < S.card) :
    ∃ (f : MinkPlane →ₗ[ℝ] ℝ) (a b : MinkPlane), f ≠ 0 ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
      f a = f b ∧ ∀ x ∈ S, f x ≤ f a := by
  classical
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f₀ := e.coord 0
  let g := e.coord 1
  obtain ⟨a, ha, ham⟩ := S.exists_max_image f₀ (Finset.card_pos.mp (by omega))
  by_cases ht : ∃ b ∈ S, a ≠ b ∧ f₀ a = f₀ b
  · obtain ⟨b, hb, hab, he⟩ := ht
    refine ⟨f₀, a, b, ?_, ha, hb, hab, he, ham⟩
    intro hz
    have := LinearMap.congr_fun hz (e 0)
    simp [f₀] at this
  have hlt : ∀ x ∈ S.erase a, f₀ x < f₀ a := by
    intro x hx
    obtain ⟨hxa, hxs⟩ := Finset.mem_erase.mp hx
    exact lt_of_le_of_ne (ham x hxs) (fun h => ht ⟨x, hxs, hxa.symm, h.symm⟩)
  let slope (x : MinkPlane) := (g x - g a) / (f₀ a - f₀ x)
  obtain ⟨b, hb, hbm⟩ := (S.erase a).exists_max_image slope
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega))
  let f := slope b • f₀ + g
  have hfe (x : MinkPlane) : f x = slope b * f₀ x + g x := rfl
  have hmax (x : MinkPlane) (hx : x ∈ S.erase a) :
      g x - g a ≤ slope b * (f₀ a - f₀ x) :=
    (div_le_iff₀ (sub_pos.mpr (hlt x hx))).mp (hbm x hx)
  have he : slope b * (f₀ a - f₀ b) = g b - g a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (hlt b hb)))
  refine ⟨f, a, b, ?_, ha, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm,
    ?_, ?_⟩
  · intro hz
    have := LinearMap.congr_fun hz (e 1)
    simp [hfe, f₀, g] at this
  · rw [hfe, hfe]
    linarith
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    · have := hmax x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
      rw [hfe, hfe]
      linarith

private lemma mink_face_combination {S : Finset MinkPlane} (f : MinkPlane →ₗ[ℝ] ℝ)
    (M : ℝ) (hM : ∀ x ∈ S, f x ≤ M) {x : MinkPlane}
    (hx : x ∈ convexHull ℝ (S : Set MinkPlane)) (hfx : f x = M) :
    x ∈ convexHull ℝ ((S.filter fun y => f y = M : Finset MinkPlane) : Set MinkPlane) := by
  classical
  obtain ⟨w, hw, hsum, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hzero : ∀ y ∈ S, f y ≠ M → w y = 0 := by
    intro y hy hfy
    have he : ∑ z ∈ S, w z * (M - f z) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      simp only [map_sum, map_smul, smul_eq_mul] at hfx
      linarith
    have hnon (z : MinkPlane) (hz : z ∈ S) : 0 ≤ w z * (M - f z) :=
      mul_nonneg (hw z hz) (sub_nonneg.mpr (hM z hz))
    have hz := Finset.single_le_sum hnon hy
    rw [he] at hz
    exact (mul_eq_zero.mp (le_antisymm hz (hnon y hy))).resolve_right
      (sub_ne_zero.mpr hfy.symm)
  apply Finset.mem_convexHull'.mpr
  refine ⟨w, fun y hy => hw y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
  · rw [← hsum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot =>
      hzero y hy (fun he => hnot (Finset.mem_filter.mpr ⟨hy, he⟩))
  · exact Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => by
      rw [hzero y hy (fun he => hnot (Finset.mem_filter.mpr ⟨hy, he⟩)), zero_smul]

private lemma mink_join {K : Set MinkPlane} (hK : Convex ℝ K)
    (f g : MinkPlane →ₗ[ℝ] ℝ)
    (hinj : ∀ x y, f x = f y → g x = g y → x = y)
    {a b x : MinkPlane} (ha : a ∈ K) (hb : b ∈ K)
    (hfa : f a = f x) (hfb : f b = f x) (hga : g a ≤ g x) (hgb : g x ≤ g b) : x ∈ K := by
  by_cases hab : g a = g b
  · have hax : a = x := hinj _ _ hfa (by linarith)
    exact hax ▸ ha
  have hp : 0 < g b - g a := sub_pos.mpr (lt_of_le_of_ne (hga.trans hgb) hab)
  let t := (g x - g a) / (g b - g a)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hga) hp.le
  have ht₁ : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : (1 - t) • a + t • b = x := by
    apply hinj
    · simp [hfa, hfb]
      ring
    · have hte : t * (g b - g a) = g x - g a := div_mul_cancel₀ _ hp.ne'
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
  rw [← he]
  exact hK ha hb (sub_nonneg.mpr ht₁) ht₀ (by ring)

private def mink_side (P : Set MinkPlane) (f g : MinkPlane →ₗ[ℝ] ℝ) (x : MinkPlane) :
    Prop := ∀ y ∈ P, f y = f x → g y ≤ g x

open scoped Classical in
/-- Only points on the same side of a fiber can contribute positive weight
to a point that maximizes the second coordinate on its fiber. -/
private lemma mink_side_hull {S : Finset MinkPlane} (f g : MinkPlane →ₗ[ℝ] ℝ)
    {x : MinkPlane} (hx : x ∈ convexHull ℝ (S : Set MinkPlane))
    (hr : mink_side (convexHull ℝ (S : Set MinkPlane)) f g x) :
    x ∈ convexHull ℝ ((S.filter (mink_side (convexHull ℝ (S : Set MinkPlane)) f g) :
      Finset MinkPlane) : Set MinkPlane) := by
  classical
  let P := convexHull ℝ (S : Set MinkPlane)
  obtain ⟨w, hw, hsum, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hzero : ∀ z ∈ S, ¬ mink_side P f g z → w z = 0 := by
    intro z hz hn
    by_contra hwz
    have hwpos := lt_of_le_of_ne (hw z hz) (Ne.symm hwz)
    unfold mink_side at hn
    push Not at hn
    obtain ⟨y, hy, hfy, hgy⟩ := hn
    let a (j : MinkPlane) := if j = z then y else j
    have ha (j : MinkPlane) (hj : j ∈ S) : a j ∈ P := by
      by_cases h : j = z
      · simpa [a, h] using hy
      · exact by simpa [a, h] using subset_convexHull ℝ (S : Set MinkPlane) hj
    have hp := (convex_convexHull ℝ (S : Set MinkPlane)).sum_mem hw hsum ha
    have he : ∑ j ∈ S, w j • a j = (∑ j ∈ S, w j • j) + w z • (y - z) := by
      rw [← Finset.sum_erase_add _ _ hz, ← Finset.sum_erase_add S (fun j => w j • j) hz]
      have hsum' : ∑ j ∈ S.erase z, w j • a j = ∑ j ∈ S.erase z, w j • j :=
        Finset.sum_congr rfl fun j hj => by simp [a, Finset.ne_of_mem_erase hj]
      rw [hsum']
      simp [a, smul_sub]
    rw [he] at hp
    have hb := hr _ hp (by simp [hfy])
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at hb
    exact (not_le_of_gt (mul_pos hwpos (sub_pos.mpr hgy))) (by linarith)
  apply Finset.mem_convexHull'.mpr
  refine ⟨w, fun y hy => hw y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
  · rw [← hsum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot =>
      hzero y hy (fun he => hnot (Finset.mem_filter.mpr ⟨hy, he⟩))
  · exact Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => by
      rw [hzero y hy (fun he => hnot (Finset.mem_filter.mpr ⟨hy, he⟩)), zero_smul]

private def mink_core (P : Set MinkPlane) (u : MinkPlane) : Set MinkPlane :=
  {x | x - u ∈ P ∧ x + u ∈ P}

private lemma mink_core_convex {P : Set MinkPlane} (hP : Convex ℝ P) (u : MinkPlane) :
    Convex ℝ (mink_core P u) := by
  let A := (AffineEquiv.constVAdd ℝ MinkPlane (-u)).toAffineMap
  let B := (AffineEquiv.constVAdd ℝ MinkPlane u).toAffineMap
  have he : mink_core P u = A ⁻¹' P ∩ B ⁻¹' P := by
    ext x
    simp [mink_core, A, B, sub_eq_add_neg, add_comm]
  rw [he]
  exact (hP.affine_preimage A).inter (hP.affine_preimage B)

private def mink_face (P : Set MinkPlane) (f : MinkPlane →ₗ[ℝ] ℝ) : Set MinkPlane :=
  {x | x ∈ P ∧ ∀ y ∈ P, f y ≤ f x}

private def mink_balanced (P : Set MinkPlane) : Prop :=
  ∀ f : MinkPlane →ₗ[ℝ] ℝ, f ≠ 0 →
    ∃ d : MinkPlane, mink_face P f = (fun x => d + x) '' mink_face P (-f)

private lemma mink_face_eq {P : Set MinkPlane} (f : MinkPlane →ₗ[ℝ] ℝ)
    {p : MinkPlane} (hp : p ∈ mink_face P f) :
    mink_face P f = P ∩ f ⁻¹' {f p} := by
  ext x
  exact ⟨fun hx => ⟨hx.1, le_antisymm (hp.2 x hx.1) (hx.2 p hp.1)⟩,
    fun hx => ⟨hx.1, fun y hy => (hp.2 y hy).trans_eq hx.2.symm⟩⟩

private lemma mink_face_nonempty {P : Set MinkPlane} (hc : IsCompact P) (hn : P.Nonempty)
    (f : MinkPlane →ₗ[ℝ] ℝ) : (mink_face P f).Nonempty :=
  hc.exists_isMaxOn hn f.continuous_of_finiteDimensional.continuousOn

private lemma mink_face_geom {P : Set MinkPlane} (hc : IsCompact P) (hP : Convex ℝ P)
    (hn : P.Nonempty) (f : MinkPlane →ₗ[ℝ] ℝ) :
    IsCompact (mink_face P f) ∧ Convex ℝ (mink_face P f) := by
  obtain ⟨p, hp⟩ := mink_face_nonempty hc hn f
  rw [mink_face_eq f hp]
  exact ⟨hc.inter_right (isClosed_singleton.preimage f.continuous_of_finiteDimensional),
    hP.inter ((convex_singleton _).is_linear_preimage f.isLinear)⟩

private lemma mink_face_add {A B : Set MinkPlane} (f : MinkPlane →ₗ[ℝ] ℝ)
    (_ha : A.Nonempty) (_hb : B.Nonempty) :
    mink_face (A + B) f = mink_face A f + mink_face B f := by
  ext x
  constructor
  · rintro ⟨⟨a, ha', b, hb', rfl⟩, hx⟩
    refine ⟨a, ⟨ha', ?_⟩, b, ⟨hb', ?_⟩, rfl⟩
    · intro y hy
      simpa only [map_add, add_le_add_iff_right] using hx (y + b) (add_mem_add hy hb')
    · intro y hy
      simpa only [map_add, add_le_add_iff_left] using hx (a + y) (add_mem_add ha' hy)
  · rintro ⟨a, ha', b, hb', rfl⟩
    refine ⟨add_mem_add ha'.1 hb'.1, ?_⟩
    rintro - ⟨y, hy, z, hz, rfl⟩
    simpa only [map_add] using add_le_add (ha'.2 y hy) (hb'.2 z hz)

private lemma mink_add_subset_cancel {A B C : Set MinkPlane}
    (hB : Convex ℝ B) (hBc : IsClosed B) (hCc : IsCompact C) (hCn : C.Nonempty)
    (h : A + C ⊆ B + C) : A ⊆ B := by
  intro a ha
  by_contra hn
  obtain ⟨f, s, hbound, hsep⟩ := geometric_hahn_banach_closed_point hB hBc hn
  obtain ⟨c, hc, hmax⟩ := hCc.exists_isMaxOn hCn f.continuous.continuousOn
  obtain ⟨b, hb, d, hd, he⟩ := h (add_mem_add ha hc)
  have he' := congrArg f he
  simp only [map_add] at he'
  have h₁ := hbound b hb
  have h₂ : f d ≤ f c := hmax hd
  linarith

private lemma mink_balanced_cancel {A B : Set MinkPlane}
    (hA : Convex ℝ A) (hAc : IsCompact A) (hAn : A.Nonempty)
    (hB : Convex ℝ B) (hBc : IsCompact B) (hBn : B.Nonempty)
    (h : mink_balanced (A + B)) (hbal : mink_balanced B) : mink_balanced A := by
  intro f hf
  obtain ⟨d, hd⟩ := h f hf
  obtain ⟨e, he⟩ := hbal f hf
  rw [mink_face_add f hAn hBn, mink_face_add (-f) hAn hBn, he] at hd
  let L := mink_face A f
  let R := (fun x : MinkPlane => (d - e) + x) '' mink_face A (-f)
  let C := mink_face B f
  have hsum : L + C = R + C := by
    change mink_face A f + mink_face B f = R + mink_face B f
    rw [he, hd]
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(d - e) + a, ⟨a, ha, rfl⟩, e + b, ⟨b, hb, rfl⟩, by dsimp only; abel⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, add_mem_add ha hb, by
        change d + (a + b) = (d - e + a) + (e + b)
        abel⟩
  have hL := mink_face_geom hAc hA hAn f
  have hR := mink_face_geom hAc hA hAn (-f)
  have hRc : IsCompact R := hR.1.image (continuous_const.add continuous_id)
  have hRv : Convex ℝ R :=
    hR.2.affine_image (AffineEquiv.constVAdd ℝ MinkPlane (d - e)).toAffineMap
  have hC := (mink_face_geom hBc hB hBn f).1
  have hCn := mink_face_nonempty hBc hBn f
  exact ⟨d - e, le_antisymm
    (mink_add_subset_cancel hRv hRc.isClosed hC hCn hsum.le)
    (mink_add_subset_cancel hL.2 hL.1.isClosed hC hCn hsum.ge)⟩

private lemma mink_face_segment {x y : MinkPlane} (f : MinkPlane →ₗ[ℝ] ℝ)
    (h : f x < f y) : mink_face (segment ℝ x y) f = {y} := by
  have he (a b : ℝ) (hab : a + b = 1) :
      f (a • x + b • y) = f y - a * (f y - f x) := by
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination f y * hab
  have hb : ∀ z ∈ segment ℝ x y, f z ≤ f y := by
    rintro z ⟨a, b, ha, _, hab, rfl⟩
    rw [he a b hab]
    exact sub_le_self _ (mul_nonneg ha (sub_nonneg.mpr h.le))
  rw [mink_face_eq f ⟨right_mem_segment ℝ _ _, hb⟩]
  ext z
  constructor
  · rintro ⟨⟨a, b, _, _, hab, rfl⟩, hz⟩
    change f (a • x + b • y) = f y at hz
    rw [he a b hab, sub_eq_self] at hz
    have ha := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h.ne')
    have hb : b = 1 := by linarith
    simp [ha, hb]
  · rintro (rfl : z = y)
    exact ⟨right_mem_segment ℝ _ _, rfl⟩

private lemma mink_segment_balanced (u : MinkPlane) :
    mink_balanced (segment ℝ (-u) u) := by
  intro f _
  rcases lt_trichotomy (f (-u)) (f u) with h | h | h
  · have h' : (-f) u < (-f) (-u) := by simpa only [LinearMap.neg_apply, neg_lt_neg_iff]
    refine ⟨u + u, ?_⟩
    rw [mink_face_segment f h, segment_symm ℝ (-u) u, mink_face_segment (-f) h']
    simp [add_assoc]
  · have he (x : MinkPlane) (hx : x ∈ segment ℝ (-u) u) : f x = f u := by
      obtain ⟨a, b, _, _, hab, rfl⟩ := hx
      simp only [map_add, map_smul, smul_eq_mul, h, ← add_mul, hab, one_mul]
    refine ⟨0, ?_⟩
    simp only [zero_add, image_id']
    ext x
    constructor <;> intro hx <;>
      exact ⟨hx.1, fun y hy => by simp [he y hy, he x hx.1]⟩
  · have h' : (-f) (-u) < (-f) u := by simpa only [LinearMap.neg_apply, neg_lt_neg_iff]
    refine ⟨-u + -u, ?_⟩
    rw [mink_face_segment (-f) h', segment_symm ℝ (-u) u, mink_face_segment f h]
    simp [add_assoc]

/-- Removing the segment spanned by an exposed edge coalesces its endpoints. -/
private lemma mink_strip (S : Finset MinkPlane) (hS : 1 < S.card)
    (hs : mink_balanced (convexHull ℝ (S : Set MinkPlane))) :
    ∃ (T : Finset MinkPlane) (u : MinkPlane), T.card < S.card ∧ T.Nonempty ∧
      convexHull ℝ (S : Set MinkPlane) =
        convexHull ℝ (T : Set MinkPlane) + segment ℝ (-u) u := by
  classical
  let P := convexHull ℝ (S : Set MinkPlane)
  have hP : Convex ℝ P := convex_convexHull _ _
  have hPc : IsCompact P := S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, a₀, b₀, hf, ha₀, hb₀, hab₀, hfab, hmax₀⟩ := mink_exposed_pair S hS
  have hfd : f (b₀ - a₀) = 0 := by simp [hfab]
  obtain ⟨g, hg, hcoord⟩ := mink_coordinates f hf (b₀ - a₀)
    (sub_ne_zero.mpr hab₀.symm) hfd
  have hinj (x y : MinkPlane) (h₁ : f x = f y) (h₂ : g x = g y) : x = y := by
    apply sub_eq_zero.mp
    simpa [h₂] using hcoord (x - y) (by simp [h₁])
  let M := f a₀
  let F := S.filter fun x => f x = M
  have ha₀F : a₀ ∈ F := Finset.mem_filter.mpr ⟨ha₀, rfl⟩
  have hb₀F : b₀ ∈ F := Finset.mem_filter.mpr ⟨hb₀, hfab.symm⟩
  obtain ⟨a, haF, hamin⟩ := F.exists_min_image g ⟨a₀, ha₀F⟩
  obtain ⟨b, hbF, hbmax⟩ := F.exists_max_image g ⟨b₀, hb₀F⟩
  obtain ⟨haS, hfa⟩ := Finset.mem_filter.mp haF
  obtain ⟨hbS, hfb⟩ := Finset.mem_filter.mp hbF
  have ha : a ∈ P := subset_convexHull _ _ haS
  have hb : b ∈ P := subset_convexHull _ _ hbS
  have habg : g a < g b := by
    have hd := hg
    rw [map_sub] at hd
    linarith [hamin a₀ ha₀F, hbmax b₀ hb₀F]
  let u := (2 : ℝ)⁻¹ • (b - a)
  let p := a + u
  have hfu : f u = 0 := by simp [u, hfa, hfb]
  have hgu : 0 < g u := by
    simpa [u] using mul_pos (by norm_num : 0 < (2 : ℝ)⁻¹) (sub_pos.mpr habg)
  have htwo : u + u = b - a := by
    dsimp [u]
    rw [← add_smul]
    norm_num
  have hp₁ : p - u = a := by simp [p]
  have hp₂ : p + u = b := by dsimp [p]; rw [add_assoc, htwo]; abel
  have hfp : f p = M := by simp [p, hfa, hfu]
  have hM : ∀ x ∈ P, f x ≤ M := mink_bound f M hmax₀
  have htop (x : MinkPlane) (hx : x ∈ P) (hfx : f x = M) : g a ≤ g x ∧ g x ≤ g b := by
    have hxF := mink_face_combination f M hmax₀ hx hfx
    refine ⟨?_, mink_bound g (g b) hbmax x hxF⟩
    simpa using mink_bound (-g) (-g a) (fun y hy => by simpa using hamin y hy) x hxF
  let Q := mink_core P u
  have hQ : Convex ℝ Q := mink_core_convex hP u
  have hp : p ∈ Q := ⟨hp₁ ▸ ha, hp₂ ▸ hb⟩
  have hwide (x : MinkPlane) (hx : x ∈ P) : ∃ q ∈ Q, f q = f x := by
    obtain ⟨d, hd⟩ := hs f hf
    have opposite (y : MinkPlane) (hy : y ∈ P) (hfy : f y = M) :
        y - d ∈ mink_face P (-f) := by
      have hy' : y ∈ mink_face P f := ⟨hy, fun z hz => (hM z hz).trans_eq hfy.symm⟩
      rw [hd] at hy'
      obtain ⟨z, hz, rfl⟩ := hy'
      simpa only [add_sub_cancel_left] using hz
    have hamin := opposite a ha hfa
    have hbmin := opposite b hb hfb
    have hp' : p - d ∈ Q := by
      constructor
      · rw [show p - d - u = p - u - d by abel, hp₁]
        exact hamin.1
      · rw [show p - d + u = p + u - d by abel, hp₂]
        exact hbmin.1
    have hlo : f (p - d) ≤ f x := by
      have hh := hamin.2 x hx
      simp only [LinearMap.neg_apply, map_sub] at hh
      simp only [p, hfu, map_sub, map_add, add_zero]
      linarith
    have hhi : f x ≤ f p := (hM x hx).trans_eq hfp.symm
    exact (hQ.is_linear_image f.isLinear).ordConnected.out
      (mem_image_of_mem f hp') (mem_image_of_mem f hp) ⟨hlo, hhi⟩
  let R := mink_side P f g
  let L := mink_side P f (-g)
  have hright (x : MinkPlane) (hx : x ∈ P) (hr : R x) : x - u ∈ Q := by
    obtain ⟨q, hq, hfq⟩ := hwide x hx
    have hge := hr (q + u) hq.2 (by simp [hfu, hfq])
    constructor
    · apply mink_join hP f g hinj hq.1 hx
      · simp [hfu, hfq]
      · simp [hfu]
      · simp only [map_add, map_sub] at hge ⊢
        linarith
      · simp only [map_sub]
        linarith
    · simpa using hx
  have hleft (x : MinkPlane) (hx : x ∈ P) (hl : L x) : x + u ∈ Q := by
    obtain ⟨q, hq, hfq⟩ := hwide x hx
    have hle := hl (q - u) hq.1 (by simp [hfu, hfq])
    constructor
    · simpa using hx
    · apply mink_join hP f g hinj hx hq.2
      · simp [hfu]
      · simp [hfu, hfq]
      · simp only [map_add]
        linarith
      · simp at hle ⊢
        linarith
  have hdisj (x : MinkPlane) (hx : x ∈ P) (hl : L x) (hr : R x) : False := by
    obtain ⟨q, hq, hfq⟩ := hwide x hx
    have hl' := hl (q - u) hq.1 (by simp [hfu, hfq])
    have hr' := hr (q + u) hq.2 (by simp [hfu, hfq])
    simp at hl' hr'
    linarith
  let v (x : MinkPlane) := if R x then x - u else x + u
  let B := S.filter fun x => L x ∨ R x
  let T := B.image v
  let K := convexHull ℝ (T : Set MinkPlane)
  have hK : Convex ℝ K := convex_convexHull _ _
  have hKQ : K ⊆ Q := by
    apply convexHull_min _ hQ
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyS, hyLR⟩ := Finset.mem_filter.mp hy
    have hyP : y ∈ P := subset_convexHull _ _ hyS
    by_cases hyr : R y
    · simpa [v, hyr] using hright y hyP hyr
    · simpa [v, hyr] using hleft y hyP (hyLR.resolve_right hyr)
  have hmove (x : MinkPlane) (hx : x ∈ P) :
      (R x → x - u ∈ K) ∧ (L x → x + u ∈ K) := by
    constructor
    · intro hr
      have he := mink_side_hull f g hx hr
      let A := (AffineEquiv.constVAdd ℝ MinkPlane (-u)).toAffineMap
      have hmap : A '' convexHull ℝ (↑(S.filter R) : Set MinkPlane) ⊆ K := by
        rw [A.image_convexHull]
        apply convexHull_min _ hK
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨hyS, hyr⟩ := Finset.mem_filter.mp hy
        exact subset_convexHull _ _ (Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨hyS, Or.inr hyr⟩, by simp [A, v, hyr, sub_eq_add_neg, add_comm]⟩)
      simpa [A, sub_eq_add_neg, add_comm] using hmap (mem_image_of_mem A he)
    · intro hl
      have he := mink_side_hull f (-g) hx hl
      let A := (AffineEquiv.constVAdd ℝ MinkPlane u).toAffineMap
      have hmap : A '' convexHull ℝ (↑(S.filter L) : Set MinkPlane) ⊆ K := by
        rw [A.image_convexHull]
        apply convexHull_min _ hK
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hy
        have hyr : ¬ R y := hdisj y (subset_convexHull _ _ hyS) hyl
        exact subset_convexHull _ _ (Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨hyS, Or.inl hyl⟩, by simp [A, v, hyr, add_comm]⟩)
      simpa [A, add_comm] using hmap (mem_image_of_mem A he)
  have hends (x : MinkPlane) (hx : x ∈ P) :
      ∃ l r, l ∈ P ∧ r ∈ P ∧ f l = f x ∧ f r = f x ∧ L l ∧ R r := by
    let U := P ∩ f ⁻¹' {f x}
    have hUc : IsCompact U := hPc.inter_right
      (isClosed_singleton.preimage f.continuous_of_finiteDimensional)
    have hUne : U.Nonempty := ⟨x, hx, rfl⟩
    obtain ⟨l, hl, hmin⟩ := hUc.exists_isMinOn hUne g.continuous_of_finiteDimensional.continuousOn
    obtain ⟨r, hr, hmax⟩ := hUc.exists_isMaxOn hUne g.continuous_of_finiteDimensional.continuousOn
    refine ⟨l, r, hl.1, hr.1, hl.2, hr.2, ?_, ?_⟩
    · intro y hy hfy
      simpa using hmin ⟨hy, hfy.trans hl.2⟩
    · intro y hy hfy
      exact hmax ⟨hy, hfy.trans hr.2⟩
  have heq : P = K + segment ℝ (-u) u := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨l, r, hl, hr, hfl, hfr, hL, hR⟩ := hends x hx
      have hl' : l ∈ K + segment ℝ (-u) u := Set.mem_add.mpr
        ⟨l + u, (hmove l hl).2 hL, -u, left_mem_segment ℝ _ _, by simp⟩
      have hr' : r ∈ K + segment ℝ (-u) u := Set.mem_add.mpr
        ⟨r - u, (hmove r hr).1 hR, u, right_mem_segment ℝ _ _, by simp⟩
      apply mink_join (hK.add (convex_segment _ _)) f g hinj hl' hr' hfl hfr
      · simpa using hL x hx hfl.symm
      · exact hR x hx hfr.symm
    · rintro x ⟨q, hq, z, hz, rfl⟩
      have hh := image_segment ℝ (AffineEquiv.constVAdd ℝ MinkPlane q).toAffineMap (-u) u
      have hqz := mem_image_of_mem (AffineEquiv.constVAdd ℝ MinkPlane q).toAffineMap hz
      rw [hh] at hqz
      exact hP.segment_subset (by simpa [sub_eq_add_neg] using (hKQ hq).1)
        (hKQ hq).2 hqz
  have hLa : L a := by
    intro y hy hfy
    simpa using (htop y hy (hfy.trans hfa)).1
  have hRb : R b := by
    intro y hy hfy
    exact (htop y hy (hfy.trans hfb)).2
  have hna : ¬ R a := hdisj a ha hLa
  have hv : v a = v b := by
    simp only [v, hna, hRb, if_false, if_true]
    rw [← hp₂]
    simp [p]
  have hcard : T.card < S.card := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun x => L x ∨ R x) S)
    have hlt : T.card < B.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro he
      have hi := Finset.card_image_iff.mp he
      have hab := hi (Finset.mem_filter.mpr ⟨haS, Or.inl hLa⟩)
        (Finset.mem_filter.mpr ⟨hbS, Or.inr hRb⟩) hv
      exact (ne_of_lt habg) (congrArg g hab)
    exact hlt.trans_le hle
  refine ⟨T, u, hcard, ?_, heq⟩
  exact ⟨v a, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, Or.inl hLa⟩, rfl⟩⟩

private lemma mink_segment_reflect (u : MinkPlane) {x : MinkPlane}
    (hx : x ∈ segment ℝ (-u) u) : -x ∈ segment ℝ (-u) u := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨b, a, hb, ha, by linarith, ?_⟩
  simp only [smul_neg, neg_add_rev, neg_neg]

private lemma mink_balanced_symmetric (S : Finset MinkPlane)
    (h : mink_balanced (convexHull ℝ (S : Set MinkPlane))) :
    ∃ c : MinkPlane, ∀ x ∈ convexHull ℝ (S : Set MinkPlane), c + (c - x) ∈
      convexHull ℝ (S : Set MinkPlane) := by
  classical
  induction S using (measure (Finset.card : Finset MinkPlane → ℕ)).wf.induction with
  | h S ih =>
    by_cases hS : 1 < S.card
    · obtain ⟨T, u, hcard, hT, he⟩ := mink_strip S hS h
      rw [he] at h ⊢
      let A := convexHull ℝ (T : Set MinkPlane)
      have hBc : IsCompact (segment ℝ (-u) u) := by
        rw [← convexHull_pair (𝕜 := ℝ)]
        exact ((Set.finite_singleton u).insert (-u)).isCompact_convexHull (𝕜 := ℝ)
      have hbal : mink_balanced A :=
        mink_balanced_cancel (convex_convexHull _ _) (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
          (hT.to_set.mono (subset_convexHull _ _)) (convex_segment _ _)
          hBc ⟨u, right_mem_segment ℝ _ _⟩ h (mink_segment_balanced _)
      obtain ⟨c, hc⟩ := ih T hcard hbal
      refine ⟨c, ?_⟩
      rintro - ⟨a, ha, b, hb, rfl⟩
      exact ⟨c + (c - a), hc a ha, -b, mink_segment_reflect u hb, by
        change c + (c - a) + -b = c + (c - (a + b))
        abel⟩
    · obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
      have hsub := convexHull_min (𝕜 := ℝ) (show (S : Set MinkPlane) ⊆ {c} from fun x hx => by
        simpa using hc hx)
        (convex_singleton c)
      exact ⟨c, fun x hx => by obtain rfl := mem_singleton_iff.mp (hsub hx); simpa using hx⟩

private lemma mink_surjective {f : MinkPlane →ₗ[ℝ] ℝ} (hf : f ≠ 0) : Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  intro r
  exact ⟨(r / f x) • x, by simp [hx]⟩

private lemma mink_face_not_interior {P : Set MinkPlane} {f : MinkPlane →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) {x : MinkPlane} (hx : x ∈ mink_face P f) :
    x ∉ interior P := by
  intro hi
  have hb : P ⊆ f ⁻¹' Iic (f x) := hx.2
  have hopen := f.isOpenMap_of_finiteDimensional (mink_surjective hf)
  have h := hopen.interior_preimage_subset_preimage_interior (interior_mono hb hi)
  simp at h

private lemma mink_separate {A B : Set MinkPlane}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (ha : (interior A).Nonempty) (hb : (interior B).Nonempty)
    (hdis : Disjoint (interior A) (interior B)) :
    ∃ (g : MinkPlane →ₗ[ℝ] ℝ) (s : ℝ), g ≠ 0 ∧
      (∀ a ∈ A, g a ≤ s) ∧ ∀ b ∈ B, s ≤ g b := by
  obtain ⟨g, s, hleft, hright⟩ :=
    geometric_hahn_banach_open_open hA.interior isOpen_interior hB.interior isOpen_interior hdis
  refine ⟨g.toLinearMap, s, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have hl := hleft a ha
    have hr := hright b hb
    change g.toLinearMap a < s at hl
    change s < g.toLinearMap b at hr
    rw [h, LinearMap.zero_apply] at hl hr
    exact hl.not_gt hr
  · intro a ha'
    have hm := closure_minimal (s := interior A) (t := g ⁻¹' Iic s)
      (fun x hx => (hleft x hx).le) (isClosed_Iic.preimage g.continuous)
    rw [hA.closure_interior_eq_closure_of_nonempty_interior ha] at hm
    exact hm (subset_closure ha')
  · intro b hb'
    have hm := closure_minimal (s := interior B) (t := g ⁻¹' Ici s)
      (fun x hx => (hright x hx).le) (isClosed_Ici.preimage g.continuous)
    rw [hB.closure_interior_eq_closure_of_nonempty_interior hb] at hm
    exact hm (subset_closure hb')

private lemma mink_face_coordinates {f : MinkPlane →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ g : MinkPlane →ₗ[ℝ] ℝ, ∀ x y, f x = f y → g x = g y → x = y := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let u := f (b 1) • b 0 - f (b 0) • b 1
  have hfu : f u = 0 := by simp [u]; ring
  have hu : u ≠ 0 := by
    intro hz
    have h₀ := congrArg (b.coord 0) hz
    have h₁ := congrArg (b.coord 1) hz
    simp [u, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide] at h₀ h₁
    apply hf
    apply b.ext
    intro i
    fin_cases i <;> simp [h₀, h₁]
  obtain ⟨g, _, hcoord⟩ := mink_coordinates f hf u hu hfu
  refine ⟨g, fun x y h₁ h₂ => sub_eq_zero.mp ?_⟩
  simpa [h₂] using hcoord (x - y) (by simp [h₁])

private lemma mink_width_pos {P : Set MinkPlane} (hi : (interior P).Nonempty)
    {f : MinkPlane →ₗ[ℝ] ℝ} (hf : f ≠ 0) {p q : MinkPlane}
    (hp : p ∈ mink_face P f) (hq : q ∈ mink_face P (-f)) : f q < f p := by
  have hle := hp.2 q hq.1
  refine lt_of_le_of_ne hle ?_
  intro he
  obtain ⟨x, hx⟩ := hi
  have hlo : f q ≤ f x := by simpa using hq.2 x (interior_subset hx)
  have hhi := hp.2 x (interior_subset hx)
  exact mink_face_not_interior hf (show x ∈ mink_face P f from
    ⟨interior_subset hx, fun y hy => (hp.2 y hy).trans (by linarith)⟩) hx

private lemma mink_face_image_interval {P : Set MinkPlane} (hc : IsCompact P) (hP : Convex ℝ P)
    (hn : P.Nonempty) (f g : MinkPlane →ₗ[ℝ] ℝ) :
    ∃ a b : MinkPlane, a ∈ mink_face P f ∧ b ∈ mink_face P f ∧ g a ≤ g b ∧
      g '' mink_face P f = Icc (g a) (g b) := by
  let F := mink_face P f
  have hnF : F.Nonempty := mink_face_nonempty hc hn f
  have hF := mink_face_geom hc hP hn f
  obtain ⟨a, ha, hamin⟩ := hF.1.exists_isMinOn hnF g.continuous_of_finiteDimensional.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hF.1.exists_isMaxOn hnF g.continuous_of_finiteDimensional.continuousOn
  refine ⟨a, b, ha, hb, hamin hb, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hamin hx, hbmax hx⟩
  · exact (hF.2.is_linear_image g.isLinear).ordConnected.out
      (mem_image_of_mem g ha) (mem_image_of_mem g hb)

/-! ### Functionals on the plane -/

/-- A functional vanishing at a nonzero vector of the kernel of another one vanishes on
that kernel. -/
private lemma ker_vanish {φ χ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {u : MinkPlane} (hu : u ≠ 0)
    (hφu : φ u = 0) (hχu : χ u = 0) {w : MinkPlane} (hw : φ w = 0) : χ w = 0 := by
  obtain ⟨g, _, hcoord⟩ := mink_coordinates φ hφ u hu hφu
  rw [hcoord w hw, map_smul, hχu, smul_zero]

private lemma ker_cross {φ χ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {u : MinkPlane} (hu : u ≠ 0)
    (hφu : φ u = 0) (hχu : χ u = 0) (a b : MinkPlane) : φ b * χ a = φ a * χ b := by
  have h := ker_vanish hφ hu hφu hχu (w := φ b • a - φ a • b)
    (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
  simp only [map_sub, map_smul, smul_eq_mul] at h
  linarith

/-! ### End points of the level sections -/

/-- The end points of the section of a set by a level line. -/
private def ends (φ ψ : MinkPlane →ₗ[ℝ] ℝ) (K : Set MinkPlane) (t : ℝ) : Set MinkPlane :=
  {x | x ∈ K ∧ φ x = t ∧
    ((∀ y ∈ K, φ y = t → ψ x ≤ ψ y) ∨ (∀ y ∈ K, φ y = t → ψ y ≤ ψ x))}

private lemma ends_null {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    (K : Set MinkPlane) (t : ℝ) : volume (ψ '' ends φ ψ K t) = 0 := by
  have hsub : ends φ ψ K t ⊆
      {x | x ∈ K ∧ φ x = t ∧ ∀ y ∈ K, φ y = t → ψ x ≤ ψ y} ∪
      {x | x ∈ K ∧ φ x = t ∧ ∀ y ∈ K, φ y = t → ψ y ≤ ψ x} := by
    rintro x ⟨hx, hxt, h | h⟩
    · exact Or.inl ⟨hx, hxt, h⟩
    · exact Or.inr ⟨hx, hxt, h⟩
  have h1 : ({x | x ∈ K ∧ φ x = t ∧ ∀ y ∈ K, φ y = t → ψ x ≤ ψ y}).Subsingleton := by
    rintro x ⟨hx, hxt, hxm⟩ y ⟨hy, hyt, hym⟩
    exact hinj x y (hxt.trans hyt.symm) (le_antisymm (hxm y hy hyt) (hym x hx hxt))
  have h2 : ({x | x ∈ K ∧ φ x = t ∧ ∀ y ∈ K, φ y = t → ψ y ≤ ψ x}).Subsingleton := by
    rintro x ⟨hx, hxt, hxm⟩ y ⟨hy, hyt, hym⟩
    exact hinj x y (hxt.trans hyt.symm) (le_antisymm (hym x hx hxt) (hxm y hy hyt))
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_union]
  exact measure_union_null ((h1.image ψ).measure_zero volume) ((h2.image ψ).measure_zero volume)

/-- A point of a level section of a convex set which is not an end point of the section
is an interior point, as soon as the set has points on both sides of the level line. -/
private lemma cross_interior {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    {K : Set MinkPlane} (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    {t : ℝ} {x p q : MinkPlane} (hx : x ∈ K) (hxt : φ x = t)
    (hp : p ∈ K) (hpt : t < φ p) (hq : q ∈ K) (hqt : φ q < t)
    (he : x ∉ ends φ ψ K t) : x ∈ interior K := by
  by_contra hn
  obtain ⟨χ', hχ'⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hn
  let χ : MinkPlane →ₗ[ℝ] ℝ := χ'.toLinearMap
  have hlt : ∀ a ∈ interior K, χ a < χ x := hχ'
  have hle : ∀ a ∈ K, χ a ≤ χ x := by
    intro a ha
    have hm := closure_minimal (s := interior K) (t := χ' ⁻¹' Iic (χ' x))
      (fun z hz => (hχ' z hz).le) (isClosed_Iic.preimage χ'.continuous)
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hi] at hm
    exact hm (subset_closure ha)
  have hy : ∃ y ∈ K, φ y = t ∧ ψ y < ψ x := by
    by_contra hc
    push Not at hc
    exact he ⟨hx, hxt, Or.inl fun y hy hyt => hc y hy hyt⟩
  have hz : ∃ z ∈ K, φ z = t ∧ ψ x < ψ z := by
    by_contra hc
    push Not at hc
    exact he ⟨hx, hxt, Or.inr fun y hy hyt => hc y hy hyt⟩
  obtain ⟨y, hyK, hyt, hyx⟩ := hy
  obtain ⟨z, hzK, hzt, hxz⟩ := hz
  have hpos : 0 < ψ z - ψ y := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (ψ x - ψ y) / (ψ z - ψ y) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (by linarith) hpos
  have hθ1 : θ < 1 := by rw [hθ]; exact (div_lt_one hpos).mpr (by linarith)
  have hte : θ * (ψ z - ψ y) = ψ x - ψ y := by rw [hθ]; exact div_mul_cancel₀ _ hpos.ne'
  have hcomb : (1 - θ) • y + θ • z = x := by
    apply hinj
    · simp only [map_add, map_smul, smul_eq_mul, hyt, hzt, hxt]
      ring
    · simp only [map_add, map_smul, smul_eq_mul]
      linarith
  have hχc := congrArg χ hcomb
  simp only [map_add, map_smul, smul_eq_mul] at hχc
  have h1 : 0 ≤ (1 - θ) * (χ x - χ y) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (hle y hyK))
  have h2 : 0 ≤ θ * (χ x - χ z) := mul_nonneg hθ0.le (sub_nonneg.mpr (hle z hzK))
  have h3 : (1 - θ) * (χ x - χ y) + θ * (χ x - χ z) = 0 := by linear_combination -hχc
  have h1' : (1 - θ) * (χ x - χ y) = 0 := by linarith
  have h2' : θ * (χ x - χ z) = 0 := by linarith
  have hχy : χ x - χ y = 0 := (mul_eq_zero.mp h1').resolve_left (by linarith)
  have hχz : χ x - χ z = 0 := (mul_eq_zero.mp h2').resolve_left hθ0.ne'
  have hu : z - y ≠ 0 := by
    intro h
    have := congrArg ψ h
    simp only [map_sub, map_zero] at this
    linarith
  have hφu : φ (z - y) = 0 := by simp [hyt, hzt]
  have hχu : χ (z - y) = 0 := by
    simp only [map_sub]
    linarith
  have hc := ker_cross hφ hu hφu hχu (p - x) (q - x)
  simp only [map_sub] at hc
  have hχp : χ p - χ x ≤ 0 := sub_nonpos.mpr (hle p hp)
  have hχq : χ q - χ x ≤ 0 := sub_nonpos.mpr (hle q hq)
  have hφp : 0 < φ p - φ x := by linarith
  have hφq : φ q - φ x < 0 := by linarith
  have hl : 0 ≤ (φ q - φ x) * (χ p - χ x) := mul_nonneg_of_nonpos_of_nonpos hφq.le hχp
  have hr : (φ p - φ x) * (χ q - χ x) ≤ 0 := by
    nlinarith [mul_nonneg hφp.le (neg_nonneg.mpr hχq)]
  have hzero : (φ q - φ x) * (χ p - χ x) = 0 := by linarith
  have hχp0 : χ p - χ x = 0 := (mul_eq_zero.mp hzero).resolve_left hφq.ne
  obtain ⟨a, ha⟩ := hi
  have hc' := ker_cross hφ hu hφu hχu (a - x) (p - x)
  simp only [map_sub] at hc'
  rw [hχp0, mul_zero] at hc'
  have hχa : χ a - χ x = 0 := (mul_eq_zero.mp hc').resolve_left hφp.ne'
  linarith [hlt a ha]

/-- Two convex sets with disjoint nonempty interiors lying below a line cannot share two
points of that line. -/
private lemma top_overlap {φ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    {A B : Set MinkPlane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    (hdis : Disjoint (interior A) (interior B)) {t : ℝ}
    (hAt : ∀ a ∈ A, φ a ≤ t) (hBt : ∀ a ∈ B, φ a ≤ t)
    {x y : MinkPlane} (hxA : x ∈ A) (hxB : x ∈ B) (hyA : y ∈ A) (hyB : y ∈ B)
    (hxt : φ x = t) (hyt : φ y = t) : x = y := by
  by_contra hxy
  obtain ⟨g, s, hg, hle, hge⟩ := mink_separate hA hB hAi hBi hdis
  have hgx : g x = s := le_antisymm (hle x hxA) (hge x hxB)
  have hgy : g y = s := le_antisymm (hle y hyA) (hge y hyB)
  have hu : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hφu : φ (y - x) = 0 := by simp [hxt, hyt]
  have hgu : g (y - x) = 0 := by simp [hgx, hgy]
  obtain ⟨a, ha⟩ := hAi
  obtain ⟨b, hb⟩ := hBi
  have hφa : φ a < t := by
    refine lt_of_le_of_ne (hAt a (interior_subset ha)) fun h => ?_
    exact mink_face_not_interior hφ (show a ∈ mink_face A φ from
      ⟨interior_subset ha, fun z hz => (hAt z hz).trans_eq h.symm⟩) ha
  have hφb : φ b < t := by
    refine lt_of_le_of_ne (hBt b (interior_subset hb)) fun h => ?_
    exact mink_face_not_interior hφ (show b ∈ mink_face B φ from
      ⟨interior_subset hb, fun z hz => (hBt z hz).trans_eq h.symm⟩) hb
  have hc := ker_cross hφ hu hφu hgu (a - x) (b - x)
  simp only [map_sub] at hc
  have h1 : g a - g x ≤ 0 := by rw [hgx]; exact sub_nonpos.mpr (hle a (interior_subset ha))
  have h2 : 0 ≤ g b - g x := by rw [hgx]; exact sub_nonneg.mpr (hge b (interior_subset hb))
  have h3 : φ a - φ x < 0 := by linarith
  have h4 : φ b - φ x < 0 := by linarith
  have hl : 0 ≤ (φ b - φ x) * (g a - g x) := mul_nonneg_of_nonpos_of_nonpos h4.le h1
  have hr : (φ a - φ x) * (g b - g x) ≤ 0 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr h3.le) h2]
  have hzero : (φ b - φ x) * (g a - g x) = 0 := by linarith
  have h5 : g a - g x = 0 := (mul_eq_zero.mp hzero).resolve_left h4.ne
  have hga : g a = s := by linarith
  exact mink_face_not_interior hg (show a ∈ mink_face A g from
    ⟨interior_subset ha, fun z hz => by rw [hga]; exact hle z hz⟩) ha

/-! ### Dissections of a convex set -/

/-- A finite dissection of a planar convex set into convex pieces with interior points. -/
private structure Diss {ι : Type} (F : Set MinkPlane) (K : ι → Set MinkPlane) : Prop where
  conv : Convex ℝ F
  int : (interior F).Nonempty
  kcomp : ∀ i, IsCompact (K i)
  kconv : ∀ i, Convex ℝ (K i)
  kint : ∀ i, (interior (K i)).Nonempty
  sub : ∀ i, K i ⊆ F
  cov : F ⊆ ⋃ i, K i
  dis : ∀ i j, i ≠ j → Disjoint (interior (K i)) (interior (K j))

/-- Above a generic point of the top edge of a piece, at an interior level, there is a
piece whose bottom edge passes through the point. -/
private lemma piece_above {ι : Type} [Finite ι] {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    {t : ℝ} {x p q : MinkPlane} {i : ι} (hx : x ∈ K i) (hxt : φ x = t)
    (htop : ∀ y ∈ K i, φ y ≤ t) (hp : p ∈ F) (hpt : t < φ p) (hq : q ∈ F) (hqt : φ q < t)
    (hxF : x ∉ ends φ ψ F t) (hxK : ∀ j, x ∉ ends φ ψ (K j) t) :
    ∃ j, x ∈ K j ∧ ∀ y ∈ K j, t ≤ φ y := by
  have hxi : x ∈ interior F :=
    cross_interior hφ hinj h.conv h.int (h.sub i hx) hxt hp hpt hq hqt hxF
  let C : Set MinkPlane := ⋃ j ∈ {j | x ∉ K j}, K j
  have hC : IsClosed C :=
    (Set.toFinite {j | x ∉ K j}).isClosed_biUnion fun j _ => (h.kcomp j).isClosed
  have hxC : x ∉ C := by
    intro hc
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hc
    exact hj hxj
  obtain ⟨e, he⟩ := mink_surjective hφ 1
  have hcont : Continuous fun s : ℝ => x + s • e :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun s : ℝ => x + s • e) ⁻¹' (interior F ∩ Cᶜ)) :=
    (isOpen_interior.inter hC.isOpen_compl).preimage hcont
  have h0 : (0 : ℝ) ∈ (fun s : ℝ => x + s • e) ⁻¹' (interior F ∩ Cᶜ) := by
    simp only [mem_preimage, zero_smul, add_zero]
    exact ⟨hxi, hxC⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hs : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨hx'F, hx'C⟩ := hball hs
  obtain ⟨j, hj⟩ := mem_iUnion.mp (h.cov (interior_subset hx'F))
  have hxj : x ∈ K j := by
    by_contra hn
    exact hx'C (mem_iUnion₂.mpr ⟨j, hn, hj⟩)
  have hφx' : t < φ (x + (ε / 2) • e) := by
    simp only [map_add, map_smul, he, hxt, smul_eq_mul, mul_one]
    linarith
  refine ⟨j, hxj, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨q', hq', hq't⟩ := hc
  have hxij : x ∈ interior (K j) :=
    cross_interior hφ hinj (h.kconv j) (h.kint j) hxj hxt hj hφx' hq' hq't (hxK j)
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (htop _ hj) (not_le.mpr hφx')
  have hcl : x ∈ closure (interior (K i)) := by
    rw [(h.kconv i).closure_interior_eq_closure_of_nonempty_interior (h.kint i)]
    exact subset_closure hx
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ isOpen_interior hxij
  exact Set.disjoint_left.mp (h.dis i j hij) hz2 hz1

/-- The part of the top face of a set at a given level. -/
private def topAt (φ : MinkPlane →ₗ[ℝ] ℝ) (K : Set MinkPlane) (t : ℝ) : Set MinkPlane :=
  {x | x ∈ mink_face K φ ∧ φ x = t}

private lemma topAt_compact {K : Set MinkPlane} (hc : IsCompact K) (hP : Convex ℝ K) (hn : K.Nonempty)
    (φ : MinkPlane →ₗ[ℝ] ℝ) (t : ℝ) : IsCompact (topAt φ K t) :=
  (mink_face_geom hc hP hn φ).1.inter_right
    (isClosed_singleton.preimage φ.continuous_of_finiteDimensional)

private lemma level_le {ι : Type} [Finite ι] {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    {t : ℝ} {p q : MinkPlane} (hp : p ∈ F) (hpt : t < φ p) (hq : q ∈ F) (hqt : φ q < t) :
    volume (ψ '' ⋃ i, topAt φ (K i) t) ≤ volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) := by
  let Sp : Set MinkPlane := ends φ ψ F t ∪ ⋃ j, ends φ ψ (K j) t
  have hSp : volume (ψ '' Sp) = 0 := by
    rw [image_union, image_iUnion]
    exact measure_union_null (ends_null hinj F t)
      (measure_iUnion_null fun j => ends_null hinj (K j) t)
  have hsub : (⋃ i, topAt φ (K i) t) ⊆ (⋃ i, topAt (-φ) (K i) (-t)) ∪ Sp := by
    intro x hx
    obtain ⟨i, hxf, hxt⟩ := mem_iUnion.mp hx
    by_cases hs : x ∈ Sp
    · exact Or.inr hs
    · left
      have hxF : x ∉ ends φ ψ F t := fun hh => hs (Or.inl hh)
      have hxK : ∀ j, x ∉ ends φ ψ (K j) t :=
        fun j hh => hs (Or.inr (mem_iUnion.mpr ⟨j, hh⟩))
      obtain ⟨j, hxj, hbot⟩ := piece_above h hφ hinj hxf.1 hxt
        (fun y hy => (hxf.2 y hy).trans_eq hxt) hp hpt hq hqt hxF hxK
      refine mem_iUnion.mpr ⟨j, ⟨hxj, fun y hy => ?_⟩, ?_⟩
      · simp only [LinearMap.neg_apply, neg_le_neg_iff, hxt]
        exact hbot y hy
      · simp only [LinearMap.neg_apply, hxt]
  calc volume (ψ '' ⋃ i, topAt φ (K i) t)
      ≤ volume (ψ '' (⋃ i, topAt (-φ) (K i) (-t)) ∪ ψ '' Sp) := by
        rw [← image_union]
        exact measure_mono (image_mono hsub)
    _ ≤ volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) + volume (ψ '' Sp) := measure_union_le _ _
    _ = volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) := by rw [hSp, add_zero]

/-- At a level strictly between the extreme levels the top edges and the bottom edges of
the pieces have the same total length. -/
private lemma level_eq {ι : Type} [Finite ι] {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    {t : ℝ} {p q : MinkPlane} (hp : p ∈ F) (hpt : t < φ p) (hq : q ∈ F) (hqt : φ q < t) :
    volume (ψ '' ⋃ i, topAt φ (K i) t) = volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) := by
  refine le_antisymm (level_le h hφ hinj hp hpt hq hqt) ?_
  have hinj' : ∀ x y, (-φ) x = (-φ) y → ψ x = ψ y → x = y :=
    fun x y h1 h2 => hinj x y (by simpa using h1) h2
  have hle := level_le h (neg_ne_zero.mpr hφ) hinj' (t := -t) hq
    (by simpa using hqt) hp (by simpa using hpt)
  simpa only [neg_neg] using hle

private lemma tops_sum {ι : Type} [Fintype ι] {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y) (t : ℝ) :
    volume (ψ '' ⋃ i, topAt φ (K i) t) = ∑ i, volume (ψ '' topAt φ (K i) t) := by
  rw [image_iUnion, measure_iUnion₀ ?_ ?_, tsum_fintype]
  · intro i j hij
    change volume (ψ '' topAt φ (K i) t ∩ ψ '' topAt φ (K j) t) = 0
    apply Set.Subsingleton.measure_zero
    rintro a ⟨⟨x, hx, rfl⟩, x', hx', he⟩ b ⟨⟨y, hy, rfl⟩, y', hy', he'⟩
    have hxx : x' = x := hinj _ _ (hx'.2.trans hx.2.symm) he
    have hyy : y' = y := hinj _ _ (hy'.2.trans hy.2.symm) he'
    rw [hxx] at hx'
    rw [hyy] at hy'
    have hxy := top_overlap hφ (h.kconv i) (h.kconv j) (h.kint i) (h.kint j) (h.dis i j hij)
      (t := t) (fun a ha => (hx.1.2 a ha).trans_eq hx.2)
      (fun a ha => (hx'.1.2 a ha).trans_eq hx'.2)
      hx.1.1 hx'.1.1 hy.1.1 hy'.1.1 hx.2 hy.2
    rw [hxy]
  · intro i
    exact ((topAt_compact (h.kcomp i) (h.kconv i) ((h.kint i).mono interior_subset) φ t).image
      ψ.continuous_of_finiteDimensional).measurableSet.nullMeasurableSet

private lemma top_level {ι : Type} {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) {φ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {p : MinkPlane}
    (hp : p ∈ mink_face F φ) :
    (⋃ i, topAt φ (K i) (φ p)) = mink_face F φ ∧ (⋃ i, topAt (-φ) (K i) (-(φ p))) = ∅ := by
  constructor
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hxf, hxt⟩ := mem_iUnion.mp hx
      exact ⟨h.sub i hxf.1, fun y hy => (hp.2 y hy).trans_eq hxt.symm⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (h.cov hx.1)
      exact mem_iUnion.mpr ⟨i, ⟨hi, fun y hy => hx.2 y (h.sub i hy)⟩,
        le_antisymm (hp.2 x hx.1) (hx.2 p hp.1)⟩
  · apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨i, hxf, hxt⟩ := mem_iUnion.mp hx
    have hxt' : φ x = φ p := by simpa using hxt
    have hxtop : x ∈ mink_face (K i) φ :=
      ⟨hxf.1, fun y hy => (hp.2 y (h.sub i hy)).trans_eq hxt'.symm⟩
    exact lt_irrefl _ (mink_width_pos (h.kint i) hφ hxtop hxf)

private lemma level_sum {ι : Type} [Fintype ι] {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    (Lev : Finset ℝ) (hLev : ∀ i, ∀ x ∈ mink_face (K i) φ, φ x ∈ Lev) :
    ∑ t ∈ Lev, volume (ψ '' ⋃ i, topAt φ (K i) t) =
      ∑ i, volume (ψ '' mink_face (K i) φ) := by
  simp only [tops_sum h hφ hinj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨x, hx⟩ := mink_face_nonempty (h.kcomp i) ((h.kint i).mono interior_subset) φ
  rw [Finset.sum_eq_single (φ x)]
  · have he : topAt φ (K i) (φ x) = mink_face (K i) φ := by
      ext y
      exact ⟨fun hy => hy.1, fun hy => ⟨hy, le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)⟩⟩
    rw [he]
  · intro t _ ht
    have he : topAt φ (K i) t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro y ⟨hy, hyt⟩
      exact ht (hyt.symm.trans (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)))
    rw [he, image_empty, measure_empty]
  · intro hn
    exact absurd (hLev i x hx) hn

/-- Minkowski's dissection argument for one pair of opposite directions. If the opposite
faces of every piece have equal lengths, so do the opposite faces of the whole set. -/
private lemma dissection_len {ι : Type} [Fintype ι] {F : Set MinkPlane} {K : ι → Set MinkPlane}
    (h : Diss F K) (hFc : IsCompact F) {φ ψ : MinkPlane →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hinj : ∀ x y, φ x = φ y → ψ x = ψ y → x = y)
    (hsym : ∀ i, volume (ψ '' mink_face (K i) φ) = volume (ψ '' mink_face (K i) (-φ))) :
    volume (ψ '' mink_face F φ) = volume (ψ '' mink_face F (-φ)) := by
  classical
  have hFn : F.Nonempty := h.int.mono interior_subset
  obtain ⟨p, hp⟩ := mink_face_nonempty hFc hFn φ
  obtain ⟨q, hq⟩ := mink_face_nonempty hFc hFn (-φ)
  have hqp : φ q < φ p := mink_width_pos h.int hφ hp hq
  have hinj' : ∀ x y, (-φ) x = (-φ) y → ψ x = ψ y → x = y :=
    fun x y h1 h2 => hinj x y (by simpa using h1) h2
  choose pT hpT using fun i =>
    mink_face_nonempty (h.kcomp i) ((h.kint i).mono interior_subset) φ
  choose pB hpB using fun i =>
    mink_face_nonempty (h.kcomp i) ((h.kint i).mono interior_subset) (-φ)
  let Lev : Finset ℝ := insert (φ p) (insert (φ q)
    (Finset.univ.image (fun i => φ (pT i)) ∪ Finset.univ.image (fun i => φ (pB i))))
  have hLevT : ∀ i, ∀ x ∈ mink_face (K i) φ, φ x ∈ Lev := by
    intro i x hx
    have he : φ x = φ (pT i) := le_antisymm ((hpT i).2 x hx.1) (hx.2 _ (hpT i).1)
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hLevB : ∀ i, ∀ x ∈ mink_face (K i) (-φ), (-φ) x ∈ Lev.image (fun t => -t) := by
    intro i x hx
    have he : (-φ) x = (-φ) (pB i) := le_antisymm ((hpB i).2 x hx.1) (hx.2 _ (hpB i).1)
    rw [he]
    exact Finset.mem_image.mpr ⟨φ (pB i), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), rfl⟩
  have hmem : ∀ t ∈ Lev, t ≠ φ p → t ≠ φ q → φ q < t ∧ t < φ p := by
    intro t ht h1 h2
    have hrange : φ q ≤ t ∧ t ≤ φ p := by
      simp only [Lev, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at ht
      rcases ht with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact absurd rfl h1
      · exact absurd rfl h2
      · have hF := h.sub i (hpT i).1
        exact ⟨by simpa using hq.2 _ hF, hp.2 _ hF⟩
      · have hF := h.sub i (hpB i).1
        exact ⟨by simpa using hq.2 _ hF, hp.2 _ hF⟩
    exact ⟨lt_of_le_of_ne hrange.1 (Ne.symm h2), lt_of_le_of_ne hrange.2 h1⟩
  have hT := level_sum h hφ hinj Lev hLevT
  have hB := level_sum h (neg_ne_zero.mpr hφ) hinj' (Lev.image fun t => -t) hLevB
  rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab)] at hB
  have htot : ∑ t ∈ Lev, volume (ψ '' ⋃ i, topAt φ (K i) t) =
      ∑ t ∈ Lev, volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) := by
    rw [hT, hB]
    exact Finset.sum_congr rfl fun i _ => hsym i
  have hpL : φ p ∈ Lev := Finset.mem_insert_self _ _
  have hqL : φ q ∈ Lev.erase (φ p) :=
    Finset.mem_erase.mpr ⟨hqp.ne, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  rw [← Finset.add_sum_erase _ _ hpL, ← Finset.add_sum_erase _ _ hqL,
    ← Finset.add_sum_erase _ _ hpL, ← Finset.add_sum_erase _ _ hqL] at htot
  obtain ⟨hpt1, hpt2⟩ := top_level h hφ hp
  obtain ⟨hqb1, hqb2⟩ := top_level h (neg_ne_zero.mpr hφ) hq
  simp only [LinearMap.neg_apply, neg_neg] at hqb1 hqb2
  rw [hpt1, hpt2, hqb1, hqb2, image_empty, measure_empty, zero_add, zero_add] at htot
  have hrest : ∑ t ∈ (Lev.erase (φ p)).erase (φ q), volume (ψ '' ⋃ i, topAt φ (K i) t) =
      ∑ t ∈ (Lev.erase (φ p)).erase (φ q), volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 := Finset.mem_erase.mp ht
    have ht2 := Finset.mem_erase.mp ht1.2
    obtain ⟨hlo, hhi⟩ := hmem t ht2.2 ht2.1 ht1.1
    exact level_eq h hφ hinj hp.1 hhi hq.1 hlo
  have hfin : ∑ t ∈ (Lev.erase (φ p)).erase (φ q),
      volume (ψ '' ⋃ i, topAt (-φ) (K i) (-t)) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.mpr fun t _ => ?_).ne
    refine lt_of_le_of_lt (measure_mono (image_mono ?_))
      (hFc.image ψ.continuous_of_finiteDimensional).measure_lt_top
    intro x hx
    obtain ⟨i, hxf, _⟩ := mem_iUnion.mp hx
    exact h.sub i hxf.1
  rw [hrest] at htot
  exact (ENNReal.add_left_inj hfin).mp htot

/-! ### The pieces cut out by the reflected copies -/

/-- The part of a set that its reflection in the point `d / 2` covers. -/
private def piece (F : Set MinkPlane) (d : MinkPlane) : Set MinkPlane := {x | x ∈ F ∧ d - x ∈ F}

private lemma piece_compact {F : Set MinkPlane} (hc : IsCompact F) (d : MinkPlane) :
    IsCompact (piece F d) :=
  hc.inter_right (hc.isClosed.preimage (continuous_const.sub continuous_id))

private lemma piece_convex {F : Set MinkPlane} (hF : Convex ℝ F) (d : MinkPlane) :
    Convex ℝ (piece F d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hF hx.1 hy.1 ha hb hab, ?_⟩
  have he : d - (a • x + b • y) = a • (d - x) + b • (d - y) := by
    have hd : d = a • d + b • d := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    nth_rewrite 1 [hd]
    abel
  change d - (a • x + b • y) ∈ F
  rw [he]
  exact hF hx.2 hy.2 ha hb hab

/-- Opposite faces of a set with a centre have the same length. -/
private lemma piece_sym {A : Set MinkPlane} {d : MinkPlane} (hA : ∀ x ∈ A, d - x ∈ A)
    (φ ψ : MinkPlane →ₗ[ℝ] ℝ) :
    volume (ψ '' mink_face A φ) = volume (ψ '' mink_face A (-φ)) := by
  have hface : ∀ (χ : MinkPlane →ₗ[ℝ] ℝ), ∀ x ∈ mink_face A χ, d - x ∈ mink_face A (-χ) := by
    intro χ x hx
    refine ⟨hA x hx.1, fun y hy => ?_⟩
    have h := hx.2 (d - y) (hA y hy)
    simp only [LinearMap.neg_apply, map_sub] at h ⊢
    linarith
  have he : ψ '' mink_face A (-φ) = (fun s : ℝ => ψ d + s) '' (-(ψ '' mink_face A φ)) := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := hface (-φ) x hx
      rw [neg_neg] at hx'
      refine ⟨-(ψ (d - x)), Set.neg_mem_neg.mpr ⟨d - x, hx', rfl⟩, ?_⟩
      simp only [map_sub]
      ring
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨x, hx, hxr⟩ := Set.mem_neg.mp hr
      refine ⟨d - x, hface φ x hx, ?_⟩
      simp only [map_sub, hxr]
      ring
  rw [he, image_add_left, measure_preimage_add, Measure.measure_neg]

/-- A planar convex body is balanced as soon as finitely many of its point reflections
cover its interior without overlapping. -/
private lemma planar_balanced {F : Set MinkPlane} (hc : IsCompact F) (hF : Convex ℝ F)
    (hi : (interior F).Nonempty) (D : Finset MinkPlane)
    (hcov : ∀ x ∈ interior F, ∃ d ∈ D, d - x ∈ F)
    (hpack : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ∀ x, d - x ∈ interior F → d' - x ∉ F) :
    mink_balanced F := by
  classical
  let D' : Finset MinkPlane := D.filter fun d => (interior (piece F d)).Nonempty
  let K : D' → Set MinkPlane := fun d => piece F d.val
  have hcl : closure (interior F) = F :=
    (hF.closure_interior_eq_closure_of_nonempty_interior hi).trans hc.isClosed.closure_eq
  have hint : interior F ⊆ ⋃ d : D', K d := by
    intro x hx
    obtain ⟨d, hd, hdx⟩ := hcov x hx
    have hcontd : Continuous fun y : MinkPlane => d - y := continuous_const.sub continuous_id
    have hU : IsOpen (interior F ∩ (fun y : MinkPlane => d - y) ⁻¹' interior F) :=
      isOpen_interior.inter (isOpen_interior.preimage hcontd)
    have hsub : interior F ∩ (fun y : MinkPlane => d - y) ⁻¹' interior F ⊆ piece F d :=
      fun y hy => ⟨interior_subset hy.1, interior_subset hy.2⟩
    have hdcl : d - x ∈ closure (interior F) := by
      rw [hcl]
      exact hdx
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hdcl
      ((fun y : MinkPlane => d - y) ⁻¹' interior F) (isOpen_interior.preimage hcontd)
      (by
        change d - (d - x) ∈ interior F
        rw [sub_sub_cancel]
        exact hx)
    have hne : (interior (piece F d)).Nonempty := ⟨z, interior_maximal hsub hU ⟨hz2, hz1⟩⟩
    exact mem_iUnion.mpr ⟨⟨d, Finset.mem_filter.mpr ⟨hd, hne⟩⟩, interior_subset hx, hdx⟩
  have hdiss : Diss F K :=
    { conv := hF
      int := hi
      kcomp := fun d => piece_compact hc d.val
      kconv := fun d => piece_convex hF d.val
      kint := fun d => (Finset.mem_filter.mp d.prop).2
      sub := fun d x hx => hx.1
      cov := by
        intro x hx
        have hx' : x ∈ closure (interior F) := by
          rw [hcl]
          exact hx
        exact (closure_minimal hint
          (isClosed_iUnion_of_finite fun d : D' => (piece_compact hc d.val).isClosed)) hx'
      dis := by
        intro d d' hdd
        refine Set.disjoint_left.mpr fun z hz hz' => ?_
        have hcontd : Continuous fun y : MinkPlane => d.val - y :=
          continuous_const.sub continuous_id
        have hV : IsOpen ((fun y : MinkPlane => d.val - y) ⁻¹' interior (piece F d.val)) :=
          isOpen_interior.preimage hcontd
        have hVsub : (fun y : MinkPlane => d.val - y) ⁻¹' interior (piece F d.val) ⊆ F := by
          intro y hy
          have h1 : d.val - (d.val - y) ∈ F := (interior_subset hy : d.val - y ∈ piece F d.val).2
          rwa [sub_sub_cancel] at h1
        have hzV : d.val - z ∈ (fun y : MinkPlane => d.val - y) ⁻¹' interior (piece F d.val) := by
          change d.val - (d.val - z) ∈ interior (piece F d.val)
          rw [sub_sub_cancel]
          exact hz
        have hzi : d.val - z ∈ interior F := interior_maximal hVsub hV hzV
        exact hpack d.val (Finset.mem_filter.mp d.prop).1 d'.val (Finset.mem_filter.mp d'.prop).1
          (fun h => hdd (Subtype.ext h)) z hzi (interior_subset hz' : z ∈ piece F d'.val).2 }
  intro f hf
  have hn : F.Nonempty := hi.mono interior_subset
  obtain ⟨g, hinj⟩ := mink_face_coordinates hf
  have hlen := dissection_len hdiss hc hf hinj fun d =>
    piece_sym (A := piece F d.val) (d := d.val)
      (fun x hx => ⟨hx.2, by
        rw [sub_sub_cancel]
        exact hx.1⟩) f g
  obtain ⟨p, r, hp, hr, hpr, htop⟩ := mink_face_image_interval hc hF hn f g
  obtain ⟨q, s, hq, hs, hqs, hbot⟩ := mink_face_image_interval hc hF hn (-f) g
  rw [htop, hbot, Real.volume_Icc, Real.volume_Icc] at hlen
  have hw := congrArg ENNReal.toReal hlen
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hpr), ENNReal.toReal_ofReal (sub_nonneg.mpr hqs)] at hw
  let d := p - q
  have fg {x : MinkPlane} (hx : x ∈ mink_face F f) : f x = f p :=
    ((mink_face_eq f hp) ▸ hx).2
  have fl {x : MinkPlane} (hx : x ∈ mink_face F (-f)) : f x = f q := by
    have hh := ((mink_face_eq (-f) hq) ▸ hx).2
    change (-f) x = (-f) q at hh
    simpa using hh
  refine ⟨d, ?_⟩
  ext x
  constructor
  · intro hx
    have hxg := mem_image_of_mem g hx
    rw [htop] at hxg
    have h : g x - g d ∈ g '' mink_face F (-f) := by
      rw [hbot]
      change _ ≤ _ ∧ _ ≤ _
      simp only [d, map_sub]
      exact ⟨by linarith [hxg.1], by linarith [hxg.2]⟩
    obtain ⟨y, hy, hgy⟩ := h
    exact ⟨y, hy, hinj _ _ (by simp [d, fg hx, fl hy]) (by simp [hgy])⟩
  · rintro ⟨y, hy, rfl⟩
    have hyg := mem_image_of_mem g hy
    rw [hbot] at hyg
    have h : g (d + y) ∈ g '' mink_face F f := by
      rw [htop]
      change _ ≤ _ ∧ _ ≤ _
      simp only [d, map_sub, map_add]
      exact ⟨by linarith [hyg.1], by linarith [hyg.2]⟩
    obtain ⟨z, hz, he⟩ := h
    have he' := hinj z (d + y) (by simp [d, fg hz, fl hy]) he
    change d + y ∈ mink_face F f
    rwa [← he']

/-- A planar compact convex set without interior points lies on a line and is
centrally symmetric. -/
private lemma flat_symmetric {F : Set MinkPlane} (hc : IsCompact F) (hF : Convex ℝ F)
    (hn : F.Nonempty) (hi : ¬ (interior F).Nonempty) :
    ∃ c : MinkPlane, ∀ x ∈ F, c + (c - x) ∈ F := by
  have hspan : affineSpan ℝ F ≠ ⊤ :=
    fun h => hi (hF.interior_nonempty_iff_affineSpan_eq_top.mpr h)
  have hdir : (affineSpan ℝ F).direction ≠ ⊤ := fun h =>
    hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (hn.mono (subset_affineSpan ℝ F))).mp h)
  have hperp : (affineSpan ℝ F).directionᗮ ≠ ⊥ :=
    fun h => hdir (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨n, hn1, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  let χ : MinkPlane →ₗ[ℝ] ℝ := (innerSL ℝ n).toLinearMap
  have hχn (x : MinkPlane) : χ x = ⟪n, x⟫ := rfl
  have hχ : χ ≠ 0 := by
    intro h
    have h0 := LinearMap.congr_fun h n
    rw [hχn, LinearMap.zero_apply] at h0
    exact hn0 (inner_self_eq_zero.mp h0)
  have hconst : ∀ x ∈ F, ∀ y ∈ F, χ x = χ y := by
    intro x hx y hy
    have hmem : x - y ∈ (affineSpan ℝ F).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hx) (subset_affineSpan ℝ F hy)
    have h0 := (Submodule.mem_orthogonal' _ n).mp hn1 (x - y) hmem
    rw [inner_sub_right] at h0
    rw [hχn, hχn]
    linarith
  obtain ⟨g, hinj⟩ := mink_face_coordinates hχ
  obtain ⟨a, ha, hamin⟩ := hc.exists_isMinOn hn g.continuous_of_finiteDimensional.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hc.exists_isMaxOn hn g.continuous_of_finiteDimensional.continuousOn
  refine ⟨(1 / 2 : ℝ) • (a + b), fun x hx => ?_⟩
  have hga : g a ≤ g x := hamin hx
  have hgb : g x ≤ g b := hbmax hx
  have hxa := hconst x hx a ha
  have hxb := hconst x hx b hb
  apply mink_join hF χ g hinj ha hb
  · simp only [map_add, map_sub, map_smul, smul_eq_mul]
    linarith
  · simp only [map_add, map_sub, map_smul, smul_eq_mul]
    linarith
  · simp only [map_add, map_sub, map_smul, smul_eq_mul]
    linarith
  · simp only [map_add, map_sub, map_smul, smul_eq_mul]
    linarith

/-! ### Exposed faces in space -/

private abbrev Sp := EuclideanSpace ℝ (Fin 3)

private def CS (P : Set Sp) : Prop :=
  ∃ c : Sp, ∀ x ∈ P, c + c - x ∈ P

private def expF (P : Set Sp) (f : Sp) : Set Sp :=
  {x ∈ P | ∀ y ∈ P, ⟪f, y⟫ ≤ ⟪f, x⟫}

private def UN (P : Set Sp) (f x : Sp) : Prop :=
  ∀ g : Sp, g ≠ 0 → x ∈ expF P g → ∃ t : ℝ, 0 < t ∧ g = t • f

private def FC (P : Set Sp) (b : Basis (Fin 3) ℝ Sp) : Prop :=
  ∀ (f x : Sp), f ≠ 0 → x ∈ expF P f → UN P f x →
    (∃ v ∈ lattice b, x - v ∈ expF P (-f)) ∧
    ∀ v ∈ lattice b, v ≠ 0 → x - v ∉ expF P f

private def H2' : Prop :=
  ∀ (S : Finset Sp) (b : Basis (Fin 3) ℝ Sp),
    let P := convexHull ℝ (S : Set Sp)
    (interior P).Nonempty → CS P → FC P b →
    ∀ f : Sp, f ≠ 0 → CS (expF P f)

private lemma expF_inner_eq {P : Set Sp} {f x y : Sp} (hx : x ∈ expF P f) (hy : y ∈ expF P f) :
    ⟪f, x⟫ = ⟪f, y⟫ :=
  le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

private lemma expF_convex {K : Set Sp} (hK : Convex ℝ K) (f : Sp) : Convex ℝ (expF K f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  have h1 := hx.2 z hz
  have h2 := hy.2 z hz
  simp only [inner_add_right, real_inner_smul_right]
  calc ⟪f, z⟫ = a * ⟪f, z⟫ + b * ⟪f, z⟫ := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪f, x⟫ + b * ⟪f, y⟫ :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

open Classical in
/-- The points of a finite set maximizing the inner product with a normal. -/
private noncomputable def maxPts (T : Finset Sp) (f : Sp) : Finset Sp :=
  T.filter fun x => ∀ y ∈ T, ⟪f, y⟫ ≤ ⟪f, x⟫

private lemma mem_maxPts {T : Finset Sp} {f x : Sp} :
    x ∈ maxPts T f ↔ x ∈ T ∧ ∀ y ∈ T, ⟪f, y⟫ ≤ ⟪f, x⟫ := by
  classical
  simp [maxPts]

private lemma hull_inner_le {S : Set Sp} {f : Sp} {a : ℝ}
    (h : ∀ x ∈ S, ⟪f, x⟫ ≤ a) : ∀ x ∈ convexHull ℝ S, ⟪f, x⟫ ≤ a :=
  convexHull_min h ((convex_Iic a).is_linear_preimage
    (innerSL ℝ f).toLinearMap.isLinear)

/-- The exposed face of a finite convex hull is the hull of the maximizers. -/
private lemma expF_hull (T : Finset Sp) (f : Sp) :
    expF (convexHull ℝ (T : Set Sp)) f = convexHull ℝ (maxPts T f : Set Sp) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hm⟩
    rw [Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    have hT : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hw1
      simp at hw1
    obtain ⟨p, hp, hmax⟩ := T.exists_max_image (fun x => ⟪f, x⟫) hT
    have hxp : ⟪f, p⟫ ≤ ⟪f, x⟫ := hm p (subset_convexHull ℝ _ hp)
    have hfx : ⟪f, x⟫ = ∑ y ∈ T, w y * ⟪f, y⟫ := by
      rw [← hwx, inner_sum]
      exact Finset.sum_congr rfl fun y _ => real_inner_smul_right _ _ _
    have hsum : ∑ y ∈ T, w y * (⟪f, p⟫ - ⟪f, y⟫) = ⟪f, p⟫ - ⟪f, x⟫ := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hfx, ← Finset.sum_mul, hw1, one_mul]
    have hnn : ∀ y ∈ T, 0 ≤ w y * (⟪f, p⟫ - ⟪f, y⟫) := fun y hy =>
      mul_nonneg (hw0 y hy) (sub_nonneg.2 (hmax y hy))
    have hzero : ∑ y ∈ T, w y * (⟪f, p⟫ - ⟪f, y⟫) = 0 :=
      le_antisymm (by rw [hsum]; linarith) (Finset.sum_nonneg hnn)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero
    have hout : ∀ y ∈ T, y ∉ maxPts T f → w y = 0 := by
      intro y hy hny
      rcases mul_eq_zero.1 (hterm y hy) with h | h
      · exact h
      · exfalso
        apply hny
        refine mem_maxPts.2 ⟨hy, fun z hz => ?_⟩
        have := hmax z hz
        linarith
    have hsub : maxPts T f ⊆ T := fun y hy => (mem_maxPts.1 hy).1
    rw [Finset.mem_convexHull']
    refine ⟨w, fun y hy => hw0 y (hsub hy), ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_subset hsub fun y hy hny => hout y hy hny
    · rw [← hwx]
      exact Finset.sum_subset hsub fun y hy hny => by rw [hout y hy hny, zero_smul]
  · apply convexHull_min _ (expF_convex (convex_convexHull ℝ _) f)
    intro x hx
    have hx' := mem_maxPts.1 (Finset.mem_coe.1 hx)
    exact ⟨subset_convexHull ℝ _ hx'.1, hull_inner_le (fun y hy => hx'.2 y hy)⟩

private lemma face_not_interior {P : Set Sp} {f x : Sp} (hf : f ≠ 0)
    (hx : x ∈ expF P f) : x ∉ interior P := by
  let l := (innerSL ℝ f).toLinearMap
  have hsurj : Function.Surjective l := by
    intro r
    have hpos : 0 < ⟪f, f⟫ := real_inner_self_pos.mpr hf
    refine ⟨(r / ⟪f, f⟫) • f, ?_⟩
    change ⟪f, (r / ⟪f, f⟫) • f⟫ = r
    rw [real_inner_smul_right, div_mul_cancel₀ _ hpos.ne']
  intro hi
  have hb : P ⊆ l ⁻¹' Iic (l x) := hx.2
  have hm := (l.isOpenMap_of_finiteDimensional hsurj).interior_preimage_subset_preimage_interior
    (interior_mono hb hi)
  simp at hm

/-- Reflection in the centre exchanges opposite exposed faces. -/
private lemma opp_face {P : Set Sp} {c : Sp} (hc : ∀ x ∈ P, c + c - x ∈ P) {f y : Sp}
    (hy : y ∈ expF P (-f)) : c + c - y ∈ expF P f := by
  refine ⟨hc y hy.1, fun z hz => ?_⟩
  have h := hy.2 (c + c - z) (hc z hz)
  simp only [inner_neg_left, inner_sub_right, inner_add_right] at h ⊢
  linarith

/-! ### Coordinates on the plane orthogonal to a normal -/

private lemma plane_coords {f : Sp} (hf : f ≠ 0) :
    ∃ (π : Sp →ₗ[ℝ] MinkPlane) (σ : MinkPlane →ₗ[ℝ] Sp),
      (∀ y, π (σ y) = y) ∧
      (∀ x, σ (π x) = x - ⟪f, x⟫ • ((⟪f, f⟫)⁻¹ • f)) ∧ ∀ y, ⟪f, σ y⟫ = 0 := by
  have hff : ⟪f, f⟫ ≠ 0 := (real_inner_self_pos.mpr hf).ne'
  let L : Sp →ₗ[ℝ] ℝ := (innerSL ℝ f).toLinearMap
  have hL (x : Sp) : L x = ⟪f, x⟫ := rfl
  obtain ⟨w, hwdef⟩ : ∃ w : Sp, w = (⟪f, f⟫)⁻¹ • f := ⟨_, rfl⟩
  have hw : L w = 1 := by
    rw [hL, hwdef, real_inner_smul_right, inv_mul_cancel₀ hff]
  have hsurj : Function.Surjective L := fun r => ⟨r • w, by
    rw [map_smul, hw, smul_eq_mul, mul_one]⟩
  have hrank : finrank ℝ (LinearMap.ker L) = 2 := by
    have h1 := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self, finrank_euclideanSpace,
      Fintype.card_fin] at h1
    omega
  let e : LinearMap.ker L ≃ₗ[ℝ] MinkPlane :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, finrank_euclideanSpace, Fintype.card_fin])
  let π₀ : Sp →ₗ[ℝ] Sp := LinearMap.id - L.smulRight w
  have hπ₀ (x : Sp) : π₀ x = x - L x • w := rfl
  have hker (x : Sp) : π₀ x ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, hπ₀, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  let π : Sp →ₗ[ℝ] MinkPlane := e.toLinearMap ∘ₗ (π₀.codRestrict (LinearMap.ker L) hker)
  let σ : MinkPlane →ₗ[ℝ] Sp := (LinearMap.ker L).subtype ∘ₗ e.symm.toLinearMap
  refine ⟨π, σ, ?_, ?_, ?_⟩
  · intro y
    have h1 : L (e.symm y : Sp) = 0 := (e.symm y).2
    have h2 : π₀.codRestrict (LinearMap.ker L) hker (e.symm y : Sp) = e.symm y := by
      apply Subtype.ext
      change π₀ (e.symm y : Sp) = (e.symm y : Sp)
      rw [hπ₀, h1, zero_smul, sub_zero]
    change e (π₀.codRestrict (LinearMap.ker L) hker (e.symm y : Sp)) = y
    rw [h2, e.apply_symm_apply]
  · intro x
    change ((e.symm (e (π₀.codRestrict (LinearMap.ker L) hker x)) : LinearMap.ker L) : Sp) = _
    rw [e.symm_apply_apply, ← hwdef]
    rfl
  · intro y
    exact (e.symm y).2

/-- A point of a facet whose planar image is an interior point has a unique normal. -/
private lemma unique_normal {P : Set Sp} (hi : (interior P).Nonempty) {f : Sp} (hf : f ≠ 0)
    {π : Sp →ₗ[ℝ] MinkPlane} {σ : MinkPlane →ₗ[ℝ] Sp}
    (hσπ : ∀ x, σ (π x) = x - ⟪f, x⟫ • ((⟪f, f⟫)⁻¹ • f))
    {x : Sp} (hx : x ∈ expF P f) (hxi : π x ∈ interior (π '' expF P f)) : UN P f x := by
  intro g hg hxg
  have hff : ⟪f, f⟫ ≠ 0 := (real_inner_self_pos.mpr hf).ne'
  obtain ⟨w, hwdef⟩ : ∃ w : Sp, w = (⟪f, f⟫)⁻¹ • f := ⟨_, rfl⟩
  rw [← hwdef] at hσπ
  have hfw : ⟪f, w⟫ = 1 := by
    rw [hwdef, real_inner_smul_right, inv_mul_cancel₀ hff]
  let χ : MinkPlane →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap ∘ₗ σ
  have hχ (y : MinkPlane) : χ y = ⟪g, σ y⟫ := rfl
  have hmax : π x ∈ mink_face (π '' expF P f) χ := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hχ, hχ, hσπ, hσπ, expF_inner_eq hy hx]
    have h := hxg.2 y hy.1
    simp only [inner_sub_right]
    linarith
  have hχ0 : χ = 0 := by
    by_contra hne
    exact mink_face_not_interior hne hmax hxi
  obtain ⟨z, hzdef⟩ : ∃ z : Sp, z = g - ⟪f, g⟫ • w := ⟨_, rfl⟩
  have hgz : ⟪g, z⟫ = 0 := by
    have h0 := LinearMap.congr_fun hχ0 (π g)
    rw [hχ, hσπ, LinearMap.zero_apply] at h0
    rw [hzdef]
    exact h0
  have hfz : ⟪f, z⟫ = 0 := by
    rw [hzdef, inner_sub_right, real_inner_smul_right, hfw, mul_one, sub_self]
  have hwz : ⟪w, z⟫ = 0 := by
    rw [hwdef, real_inner_smul_left, hfz, mul_zero]
  have hzz : ⟪z, z⟫ = 0 := by
    nth_rewrite 1 [hzdef]
    rw [inner_sub_left, real_inner_smul_left, hgz, hwz, mul_zero, sub_zero]
  have hz0 : z = 0 := inner_self_eq_zero.mp hzz
  have hgw : g = ⟪f, g⟫ • w := sub_eq_zero.mp (hzdef ▸ hz0)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ⟪f, g⟫ * (⟪f, f⟫)⁻¹ := ⟨_, rfl⟩
  have hgt : g = t • f := by
    rw [htdef, ← smul_smul, ← hwdef]
    exact hgw
  refine ⟨t, ?_, hgt⟩
  by_contra hneg
  push Not at hneg
  have ht0 : t ≠ 0 := fun h0 => hg (by rw [hgt, h0, zero_smul])
  have htneg : t < 0 := lt_of_le_of_ne hneg ht0
  obtain ⟨p, hp⟩ := hi
  have hpf : p ∈ expF P f := by
    refine ⟨interior_subset hp, fun y hy => ?_⟩
    have h1 := hxg.2 p (interior_subset hp)
    rw [hgt, real_inner_smul_left, real_inner_smul_left] at h1
    have h2 : ⟪f, x⟫ ≤ ⟪f, p⟫ := by nlinarith
    exact (hx.2 y hy).trans h2
  exact face_not_interior hf hpf hp

/-! ### Facet symmetry -/

private theorem facet_symmetric (S : Finset Sp) (b : Basis (Fin 3) ℝ Sp)
    (hi : (interior (convexHull ℝ (S : Set Sp))).Nonempty)
    (hcs : CS (convexHull ℝ (S : Set Sp))) (hfc : FC (convexHull ℝ (S : Set Sp)) b)
    (f : Sp) (hf : f ≠ 0) : CS (expF (convexHull ℝ (S : Set Sp)) f) := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P : Set Sp, P = convexHull ℝ (S : Set Sp) := ⟨_, rfl⟩
  rw [← hPdef] at hi hcs hfc ⊢
  have hPc : IsCompact P := by
    rw [hPdef]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨c, hc⟩ := hcs
  obtain ⟨π, σ, hπσ, hσπ, hσf⟩ := plane_coords hf
  have hff : ⟪f, f⟫ ≠ 0 := (real_inner_self_pos.mpr hf).ne'
  obtain ⟨w, hwdef⟩ : ∃ w : Sp, w = (⟪f, f⟫)⁻¹ • f := ⟨_, rfl⟩
  have hσπ' : ∀ x, σ (π x) = x - ⟪f, x⟫ • w := by
    intro x
    rw [hwdef]
    exact hσπ x
  have hfw : ⟪f, w⟫ = 1 := by
    rw [hwdef, real_inner_smul_right, inv_mul_cancel₀ hff]
  have hπw : π w = 0 := by
    have h0 := hσπ' w
    rw [hfw, one_smul, sub_self] at h0
    calc π w = π (σ (π w)) := (hπσ _).symm
      _ = 0 := by rw [h0, map_zero]
  have hinj3 : ∀ x y : Sp, ⟪f, x⟫ = ⟪f, y⟫ → π x = π y → x = y := by
    intro x y h1 h2
    have hx := hσπ' x
    have hy := hσπ' y
    rw [h2, hy, h1] at hx
    exact (sub_left_injective hx).symm
  -- the face and its planar image
  obtain ⟨T, hTdef⟩ : ∃ T : Finset Sp, T = maxPts S f := ⟨_, rfl⟩
  have hFT : expF P f = convexHull ℝ (T : Set Sp) := by
    rw [hPdef, hTdef]
    exact expF_hull S f
  have hFc : IsCompact (expF P f) := by
    rw [hFT]
    exact T.finite_toSet.isCompact_convexHull ℝ
  have hFconv : Convex ℝ (expF P f) := by
    rw [hFT]
    exact convex_convexHull ℝ _
  obtain ⟨x₀, hx₀P, hx₀max⟩ := hPc.exists_isMaxOn (hi.mono interior_subset)
    (continuous_const.inner continuous_id : Continuous fun x : Sp => ⟪f, x⟫).continuousOn
  have hx₀ : x₀ ∈ expF P f := ⟨hx₀P, fun y hy => hx₀max hy⟩
  have hlevel : ∀ x ∈ expF P f, ⟪f, x⟫ = ⟪f, x₀⟫ := fun x hx => expF_inner_eq hx hx₀
  have hF₂c : IsCompact (π '' expF P f) := hFc.image π.continuous_of_finiteDimensional
  have hF₂conv : Convex ℝ (π '' expF P f) := hFconv.linear_image π
  have hF₂n : (π '' expF P f).Nonempty := ⟨π x₀, x₀, hx₀, rfl⟩
  have hF₂ : π '' expF P f = convexHull ℝ ((T.image π : Finset MinkPlane) : Set MinkPlane) := by
    rw [Finset.coe_image, ← LinearMap.image_convexHull, ← hFT]
  have hsym₂ : ∃ c₂ : MinkPlane, ∀ y ∈ π '' expF P f, c₂ + (c₂ - y) ∈ π '' expF P f := by
    by_cases hi₂ : (interior (π '' expF P f)).Nonempty
    · have hUN : ∀ x ∈ expF P f, π x ∈ interior (π '' expF P f) → UN P f x :=
        fun x hx hxi => unique_normal hi hf hσπ hx hxi
      let V : Set Sp := {v | v ∈ lattice b ∧ ∃ x ∈ expF P f, x - v ∈ expF P (-f)}
      have hV : V.Finite := by
        have hK : IsCompact ((fun z : Sp × Sp => z.1 - z.2) '' (expF P f ×ˢ P)) :=
          (hFc.prod hPc).image (continuous_fst.sub continuous_snd)
        apply (ZSpan.setFinite_inter b hK.isBounded).subset
        rintro v ⟨hv, x, hx, hxv⟩
        exact ⟨⟨(x, x - v), ⟨hx, hxv.1⟩, by simp⟩, hv⟩
      let D : Finset MinkPlane := hV.toFinset.image fun v => π (c + c + v)
      have hbal : mink_balanced (π '' expF P f) := by
        apply planar_balanced hF₂c hF₂conv hi₂ D
        · intro x₂ hx₂
          obtain ⟨x, hx, rfl⟩ := interior_subset hx₂
          obtain ⟨⟨v, hv, hxv⟩, -⟩ := hfc f x hf hx (hUN x hx hx₂)
          refine ⟨π (c + c + v), Finset.mem_image.mpr
            ⟨v, hV.mem_toFinset.mpr ⟨hv, x, hx, hxv⟩, rfl⟩, ?_⟩
          refine ⟨c + c - (x - v), opp_face hc hxv, ?_⟩
          simp only [map_add, map_sub]
          abel
        · intro d hd d' hd' hdd x₂ hx₂ hx₂'
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hd'
          obtain ⟨hvl, a, ha, hav⟩ := hV.mem_toFinset.mp hv
          obtain ⟨hvl', a', ha', hav'⟩ := hV.mem_toFinset.mp hv'
          obtain ⟨y, hy, hπy⟩ := interior_subset hx₂
          obtain ⟨y', hy', hπy'⟩ := hx₂'
          have hlv : ⟪f, v⟫ = ⟪f, v'⟫ := by
            have h1 := expF_inner_eq hav hav'
            have h2 := hlevel a ha
            have h3 := hlevel a' ha'
            simp only [inner_neg_left, inner_sub_right] at h1
            linarith
          have hyy : y - (v - v') = y' := by
            apply hinj3
            · rw [inner_sub_right, inner_sub_right, hlevel y hy, hlevel y' hy', hlv]
              ring
            · simp only [map_sub]
              rw [hπy, hπy']
              simp only [map_add]
              abel
          have hne : v - v' ≠ 0 := fun h0 => hdd (by rw [sub_eq_zero.mp h0])
          have hUNy : UN P f y := hUN y hy (by rw [hπy]; exact hx₂)
          exact (hfc f y hf hy hUNy).2 (v - v') (Submodule.sub_mem _ hvl hvl') hne
            (hyy ▸ hy')
      rw [hF₂] at hbal ⊢
      exact mink_balanced_symmetric (T.image π) hbal
    · exact flat_symmetric hF₂c hF₂conv hF₂n hi₂
  obtain ⟨c₂, hc₂⟩ := hsym₂
  refine ⟨σ c₂ + ⟪f, x₀⟫ • w, fun x hx => ?_⟩
  obtain ⟨x', hx', hπx'⟩ := hc₂ (π x) ⟨x, hx, rfl⟩
  have he : x' = σ c₂ + ⟪f, x₀⟫ • w + (σ c₂ + ⟪f, x₀⟫ • w) - x := by
    apply hinj3
    · simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hσf, hfw,
        hlevel x hx, hlevel x' hx']
      ring
    · simp only [map_add, map_sub, map_smul, hπσ, hπw, smul_zero, add_zero]
      rw [hπx']
      abel
  rw [← he]
  exact hx'

private theorem h2' : H2' := fun S b hi hcs hfc f hf => facet_symmetric S b hi hcs hfc f hf

end OMA.FacetSym

open OMA.FacetSym in
theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1.H2 := h2'
