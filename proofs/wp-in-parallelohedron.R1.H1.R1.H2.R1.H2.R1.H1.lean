import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1

/-!
The equality case of the Brunn-Minkowski inequality for a convex body in space and its
reflection: if the half-difference body has no greater volume than the body, the body is
centrally symmetric. Only compactness, convexity and positive volume are used.

The body is symmetrized along the three coordinate axes in turn (Steiner symmetrization).
Each step keeps the volume, and the half-difference body of the symmetrized body lies in
the symmetrized half-difference body, so the volume hypothesis survives. After the three
steps the body is invariant under the three coordinate reflections, hence under the
central reflection in the origin.

The symmetry is then carried back one step at a time. Suppose that the symmetrized body
is centrally symmetric about a point c. Then the chords of the body in the axis direction
over two points reflected in c have equal lengths. The half-differences of pairs of points
of the body whose midpoints lie on the axis line through c therefore fill a closed set of
the same volume as the body. It lies in the half-difference body, which is convex and has
no greater volume, so the two sets coincide. Written with the top and the bottom of the
chords this is an inequality saying that the sum of the top over a point and the bottom
over its reflection changes along a segment by at most the second difference of a concave
function. Cutting the segment into many equal pieces makes the bound arbitrarily small.
The sum is thus constant, which is the central symmetry of the body itself.

The volumes are compared chord by chord with the product formula for the Lebesgue
measure, after splitting off one coordinate.

Every lemma is written for this file. Nothing is adapted from other proofs or reductions.
-/

open Set Module MeasureTheory Filter
open scoped BigOperators Pointwise Topology ENNReal RealInnerProductSpace

namespace OMA.BMEq

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate unit vector. -/
private noncomputable def ax (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

private lemma ax_inner (i : Fin 3) (z : E3) : ⟪ax i, z⟫ = z i := by
  rw [ax, EuclideanSpace.inner_single_left]
  simp

private lemma ax_self (i : Fin 3) : ⟪ax i, ax i⟫ = (1 : ℝ) := by
  rw [ax_inner, ax, PiLp.single_apply, if_pos rfl]

private lemma ax_orth {i j : Fin 3} (h : i ≠ j) : ⟪ax i, ax j⟫ = (0 : ℝ) := by
  rw [ax_inner, ax, PiLp.single_apply, if_neg h]

/-- The parameters of the points of a set on the line through a point in a direction. -/
private def fib (e : E3) (A : Set E3) (x : E3) : Set ℝ := {t | x + t • e ∈ A}

/-! ### Volumes by chords -/

private lemma volume_eq_of_fib (i : Fin 3) {A B : Set E3} (hA : MeasurableSet A)
    (hB : MeasurableSet B)
    (h : ∀ x, volume (fib (ax i) A x) = volume (fib (ax i) B x)) : volume A = volume B := by
  let G : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
  have hG : MeasurePreserving G :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  have hline : ∀ (t : ℝ) (y : Fin 2 → ℝ), G.symm (t, y) = G.symm (0, y) + t • ax i := by
    intro t y
    ext j
    change Fin.insertNth (α := fun _ => ℝ) i t y j =
      Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) y j + t * (ax i) j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [ax]
    · simp [ax, Fin.succAbove_ne]
  have key : ∀ C : Set E3, MeasurableSet C →
      volume C = ∫⁻ y : Fin 2 → ℝ, volume (fib (ax i) C (G.symm (0, y))) := by
    intro C hC
    rw [← hG.symm.measure_preimage hC.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm (G.symm.measurable hC)]
    refine lintegral_congr fun y => ?_
    congr 1
    ext t
    change G.symm (t, y) ∈ C ↔ G.symm (0, y) + t • ax i ∈ C
    rw [hline]
  rw [key A hA, key B hB]
  exact lintegral_congr fun y => h _

private lemma interval_eq {I : Set ℝ} (hc : IsCompact I) (hv : Convex ℝ I) (hne : I.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ I = Icc a b := by
  have h := eq_Icc_of_connected_compact (hv.isConnected hne) hc
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ Icc (sInf I) (sSup I) := h ▸ hx
  exact ⟨_, _, hx'.1.trans hx'.2, h⟩

/-- Half-differences of two segments of the same length fill a segment of that length. -/
private lemma vol_half_diff {I J : Set ℝ} (hI : IsCompact I) (hIc : Convex ℝ I)
    (hJ : IsCompact J) (hJc : Convex ℝ J) (h : volume J = volume I) (k : ℝ) :
    volume {t : ℝ | ∃ t₁ ∈ I, ∃ t₂ ∈ J, t = k + (t₁ - t₂) / 2} = volume I := by
  rcases I.eq_empty_or_nonempty with rfl | hIn
  · simp
  rcases J.eq_empty_or_nonempty with rfl | hJn
  · rw [← h]
    simp
  obtain ⟨a, b, hab, rfl⟩ := interval_eq hI hIc hIn
  obtain ⟨c, d, hcd, rfl⟩ := interval_eq hJ hJc hJn
  rw [Real.volume_Icc, Real.volume_Icc] at h
  have hlen : d - c = b - a :=
    (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp h
  have hset : {t : ℝ | ∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc c d, t = k + (t₁ - t₂) / 2} =
      Icc (k + (a - d) / 2) (k + (b - c) / 2) := by
    ext t
    constructor
    · rintro ⟨t₁, h₁, t₂, h₂, rfl⟩
      exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨(2 * (t - k) + a + d) / 2, ⟨by linarith, by linarith⟩,
        (a + d - 2 * (t - k)) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  rw [hset, Real.volume_Icc, Real.volume_Icc]
  congr 1
  linarith

private lemma fib_convex {e : E3} {A : Set E3} (hA : Convex ℝ A) (x : E3) :
    Convex ℝ (fib e A x) := by
  intro t₁ h₁ t₂ h₂ a b ha hb hab
  have h := hA (show x + t₁ • e ∈ A from h₁) (show x + t₂ • e ∈ A from h₂) ha hb hab
  obtain rfl : b = 1 - a := by linarith
  change x + (a • t₁ + (1 - a) • t₂) • e ∈ A
  convert h using 1
  simp only [smul_eq_mul]
  module

private lemma fib_compact {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {A : Set E3} (hA : IsCompact A)
    (x : E3) : IsCompact (fib e A x) := by
  have hcl : IsClosed (fib e A x) :=
    hA.isClosed.preimage (f := fun t : ℝ => x + t • e) (by fun_prop)
  refine (hA.image (f := fun p : E3 => ⟪e, p⟫ - ⟪e, x⟫) (by fun_prop)).of_isClosed_subset hcl ?_
  intro t ht
  refine ⟨x + t • e, ht, ?_⟩
  simp only [inner_add_right, inner_smul_right, he]
  ring

/-! ### Symmetrization along a direction -/

/-- The Steiner symmetral: every chord in the direction is centered on the orthogonal
hyperplane through the origin. -/
private def stein (e : E3) (K : Set E3) : Set E3 :=
  {z | ∃ t₁ t₂ : ℝ, z + t₁ • e ∈ K ∧ z + t₂ • e ∈ K ∧ t₁ - t₂ = 2 * ⟪e, z⟫}

private lemma stein_compact {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K) :
    IsCompact (stein e K) := by
  have hT : IsCompact {pq : E3 × E3 | pq ∈ K ×ˢ K ∧ pq.1 - pq.2 = ⟪e, pq.1 - pq.2⟫ • e} :=
    (hK.prod hK).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  convert hT.image (f := fun pq : E3 × E3 => pq.1 - ((1 / 2 : ℝ) * ⟪e, pq.1 + pq.2⟫) • e)
    (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨t₁, t₂, h₁, h₂, h⟩
    refine ⟨(z + t₁ • e, z + t₂ • e), ⟨⟨h₁, h₂⟩, ?_⟩, ?_⟩
    · have hi : ⟪e, z + t₁ • e - (z + t₂ • e)⟫ = t₁ - t₂ := by
        simp only [inner_sub_right, inner_add_right, inner_smul_right, he]
        ring
      change z + t₁ • e - (z + t₂ • e) = ⟪e, z + t₁ • e - (z + t₂ • e)⟫ • e
      rw [hi]
      module
    · have hi : (1 / 2 : ℝ) * ⟪e, z + t₁ • e + (z + t₂ • e)⟫ = t₁ := by
        simp only [inner_add_right, inner_smul_right, he]
        linarith
      change z + t₁ • e - ((1 / 2 : ℝ) * ⟪e, z + t₁ • e + (z + t₂ • e)⟫) • e = z
      rw [hi]
      module
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h⟩, rfl⟩
    change p - q = ⟪e, p - q⟫ • e at h
    refine ⟨(1 / 2 : ℝ) * ⟪e, p + q⟫, (1 / 2 : ℝ) * ⟪e, p + q⟫ - ⟪e, p - q⟫, ?_, ?_, ?_⟩
    · convert hp using 1
      change p - ((1 / 2 : ℝ) * ⟪e, p + q⟫) • e + ((1 / 2 : ℝ) * ⟪e, p + q⟫) • e = p
      module
    · convert hq using 1
      change p - ((1 / 2 : ℝ) * ⟪e, p + q⟫) • e +
        ((1 / 2 : ℝ) * ⟪e, p + q⟫ - ⟪e, p - q⟫) • e = q
      have h' : p - ((1 / 2 : ℝ) * ⟪e, p + q⟫) • e +
          ((1 / 2 : ℝ) * ⟪e, p + q⟫ - ⟪e, p - q⟫) • e = p - ⟪e, p - q⟫ • e := by module
      rw [h', ← h]
      abel
    · change (1 / 2 : ℝ) * ⟪e, p + q⟫ - ((1 / 2 : ℝ) * ⟪e, p + q⟫ - ⟪e, p - q⟫) =
        2 * ⟪e, p - ((1 / 2 : ℝ) * ⟪e, p + q⟫) • e⟫
      simp only [inner_sub_right, inner_add_right, inner_smul_right, he]
      ring

private lemma stein_convex {e : E3} {K : Set E3} (hK : Convex ℝ K) : Convex ℝ (stein e K) := by
  rintro z ⟨t₁, t₂, h₁, h₂, h⟩ z' ⟨s₁, s₂, g₁, g₂, g⟩ a b ha hb hab
  refine ⟨a * t₁ + b * s₁, a * t₂ + b * s₂, ?_, ?_, ?_⟩
  · have hh := hK h₁ g₁ ha hb hab
    convert hh using 1
    module
  · have hh := hK h₂ g₂ ha hb hab
    convert hh using 1
    module
  · simp only [inner_add_right, inner_smul_right]
    linear_combination a * h + b * g

private lemma fib_stein {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) (K : Set E3) (x : E3) :
    fib e (stein e K) x =
      {t | ∃ t₁ ∈ fib e K x, ∃ t₂ ∈ fib e K x, t = -⟪e, x⟫ + (t₁ - t₂) / 2} := by
  ext t
  constructor
  · rintro ⟨t₁, t₂, h₁, h₂, h⟩
    refine ⟨t + t₁, ?_, t + t₂, ?_, ?_⟩
    · change x + (t + t₁) • e ∈ K
      convert h₁ using 1
      module
    · change x + (t + t₂) • e ∈ K
      convert h₂ using 1
      module
    · rw [inner_add_right, inner_smul_right, he] at h
      linarith
  · rintro ⟨t₁, h₁, t₂, h₂, rfl⟩
    change x + t₁ • e ∈ K at h₁
    change x + t₂ • e ∈ K at h₂
    refine ⟨t₁ - (-⟪e, x⟫ + (t₁ - t₂) / 2), t₂ - (-⟪e, x⟫ + (t₁ - t₂) / 2), ?_, ?_, ?_⟩
    · convert h₁ using 1
      module
    · convert h₂ using 1
      module
    · rw [inner_add_right, inner_smul_right, he]
      ring

private lemma vol_fib_stein {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) (x : E3) :
    volume (fib e (stein e K) x) = volume (fib e K x) := by
  rw [fib_stein he]
  exact vol_half_diff (fib_compact he hK x) (fib_convex hKc x) (fib_compact he hK x)
    (fib_convex hKc x) rfl _

private lemma vol_stein (i : Fin 3) {K : Set E3} (hK : IsCompact K) (hKc : Convex ℝ K) :
    volume (stein (ax i) K) = volume K :=
  volume_eq_of_fib i (stein_compact (ax_self i) hK).measurableSet hK.measurableSet
    fun x => vol_fib_stein (ax_self i) hK hKc x

/-- The half-difference body. -/
private def dbody (K : Set E3) : Set E3 := (1 / 2 : ℝ) • (K - K)

private lemma mem_dbody {K : Set E3} {z : E3} :
    z ∈ dbody K ↔ ∃ p ∈ K, ∃ q ∈ K, z = (1 / 2 : ℝ) • (p - q) := by
  constructor
  · rintro ⟨w, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact smul_mem_smul_set (sub_mem_sub hp hq)

private lemma dbody_compact {K : Set E3} (hK : IsCompact K) : IsCompact (dbody K) := by
  unfold dbody
  rw [sub_eq_add_neg]
  exact (hK.add hK.neg).smul _

private lemma dbody_convex {K : Set E3} (hK : Convex ℝ K) : Convex ℝ (dbody K) :=
  (hK.sub hK).smul _

private lemma dbody_stein_subset (e : E3) (K : Set E3) :
    dbody (stein e K) ⊆ stein e (dbody K) := by
  intro w hw
  obtain ⟨z, ⟨t₁, t₂, h₁, h₂, h⟩, z', ⟨s₁, s₂, g₁, g₂, g⟩, rfl⟩ := mem_dbody.mp hw
  refine ⟨(t₁ - s₁) / 2, (t₂ - s₂) / 2, mem_dbody.mpr ⟨_, h₁, _, g₁, ?_⟩,
    mem_dbody.mpr ⟨_, h₂, _, g₂, ?_⟩, ?_⟩
  · module
  · module
  · simp only [inner_smul_right, inner_sub_right]
    linarith

private lemma vol_dbody_stein_le (i : Fin 3) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) : volume (dbody (stein (ax i) K)) ≤ volume (dbody K) :=
  (measure_mono (dbody_stein_subset (ax i) K)).trans
    (vol_stein i (dbody_compact hK) (dbody_convex hKc)).le

/-- Invariance under the reflection in the hyperplane orthogonal to the direction. -/
private def evenAlong (e : E3) (K : Set E3) : Prop := ∀ z ∈ K, z - (2 * ⟪e, z⟫) • e ∈ K

private lemma stein_even {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) (K : Set E3) :
    evenAlong e (stein e K) := by
  rintro z ⟨t₁, t₂, h₁, h₂, h⟩
  refine ⟨t₁, 2 * t₁ - t₂, ?_, ?_, ?_⟩
  · convert h₂ using 1
    rw [← h]
    module
  · convert h₁ using 1
    rw [← h]
    module
  · rw [inner_sub_right, inner_smul_right, he]
    linarith

private lemma stein_even_of_orth {e e' : E3} (h0 : ⟪e', e⟫ = (0 : ℝ)) {K : Set E3}
    (hK : evenAlong e' K) : evenAlong e' (stein e K) := by
  rintro z ⟨t₁, t₂, h₁, h₂, h⟩
  have h0' : ⟪e, e'⟫ = (0 : ℝ) := by rw [real_inner_comm]; exact h0
  refine ⟨t₁, t₂, ?_, ?_, ?_⟩
  · have hh := hK _ h₁
    rw [inner_add_right, inner_smul_right, h0, mul_zero, add_zero] at hh
    convert hh using 1
    module
  · have hh := hK _ h₂
    rw [inner_add_right, inner_smul_right, h0, mul_zero, add_zero] at hh
    convert hh using 1
    module
  · rw [inner_sub_right, inner_smul_right, h0']
    linarith

private lemma neg_mem_of_even {K : Set E3} (h0 : evenAlong (ax 0) K) (h1 : evenAlong (ax 1) K)
    (h2 : evenAlong (ax 2) K) : ∀ z ∈ K, -z ∈ K := by
  intro z hz
  have h := h2 _ (h1 _ (h0 z hz))
  convert h using 1
  ext j
  simp only [ax_inner]
  fin_cases j <;> simp [ax] <;> ring

/-! ### Closed subsets of full volume -/

private lemma interior_nonempty_of_pos {N : Set E3} (hN : Convex ℝ N) (hpos : 0 < volume N) :
    (interior N).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : N ⊆ frontier N := by
    intro x hx
    rw [frontier, hne, sdiff_empty]
    exact subset_closure hx
  exact hpos.ne' (measure_mono_null hsub (hN.addHaar_frontier volume))

private lemma subset_of_volume_le {M N : Set E3} (hM : IsClosed M) (hN : Convex ℝ N)
    (hMN : M ⊆ N) (hpos : 0 < volume N) (hfin : volume N ≠ ⊤) (hle : volume N ≤ volume M) :
    N ⊆ M := by
  intro x hx
  by_contra hxM
  have hint := interior_nonempty_of_pos hN hpos
  have hxc : x ∈ closure (interior N) := by
    rw [hN.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hx
  obtain ⟨y, hyM, hyN⟩ := mem_closure_iff.mp hxc Mᶜ hM.isOpen_compl hxM
  have hU : IsOpen (Mᶜ ∩ interior N) := hM.isOpen_compl.inter isOpen_interior
  have hUpos : 0 < volume (Mᶜ ∩ interior N) := hU.measure_pos volume ⟨y, hyM, hyN⟩
  have hdisj : Disjoint M (Mᶜ ∩ interior N) := disjoint_left.mpr fun a ha hb => hb.1 ha
  have hunion : volume M + volume (Mᶜ ∩ interior N) ≤ volume N := by
    rw [← measure_union hdisj hU.measurableSet]
    exact measure_mono (union_subset hMN (inter_subset_right.trans interior_subset))
  have hMfin : volume M ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hMN)
  exact lt_irrefl _ ((ENNReal.lt_add_right hMfin hUpos.ne').trans_le (hunion.trans hle))

/-! ### Pairs of points with midpoint over the center -/

/-- The half-differences of the pairs of points whose midpoint lies on the line through
the center in the direction. -/
private def mid (e c : E3) (K : Set E3) : Set E3 :=
  {w | ∃ ρ : ℝ, c + w + ρ • e ∈ K ∧ c - w + ρ • e ∈ K}

private lemma mid_subset_dbody (e c : E3) (K : Set E3) : mid e c K ⊆ dbody K := by
  rintro w ⟨ρ, h₁, h₂⟩
  exact mem_dbody.mpr ⟨_, h₁, _, h₂, by module⟩

private lemma mid_compact {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) (c : E3) {K : Set E3}
    (hK : IsCompact K) : IsCompact (mid e c K) := by
  have hT : IsCompact {pq : E3 × E3 | pq ∈ K ×ˢ K ∧
      pq.1 + pq.2 - (c + c) = ⟪e, pq.1 + pq.2 - (c + c)⟫ • e} :=
    (hK.prod hK).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  convert hT.image (f := fun pq : E3 × E3 => (1 / 2 : ℝ) • (pq.1 - pq.2)) (by fun_prop) using 1
  ext w
  constructor
  · rintro ⟨ρ, h₁, h₂⟩
    refine ⟨(c + w + ρ • e, c - w + ρ • e), ⟨⟨h₁, h₂⟩, ?_⟩, ?_⟩
    · have hs : c + w + ρ • e + (c - w + ρ • e) - (c + c) = (2 * ρ) • e := by module
      change c + w + ρ • e + (c - w + ρ • e) - (c + c) =
        ⟪e, c + w + ρ • e + (c - w + ρ • e) - (c + c)⟫ • e
      rw [hs, inner_smul_right, he, mul_one]
    · change (1 / 2 : ℝ) • (c + w + ρ • e - (c - w + ρ • e)) = w
      module
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h⟩, rfl⟩
    change p + q - (c + c) = ⟪e, p + q - (c + c)⟫ • e at h
    refine ⟨(1 / 2 : ℝ) * ⟪e, p + q - (c + c)⟫, ?_, ?_⟩
    · convert hp using 1
      change c + (1 / 2 : ℝ) • (p - q) + ((1 / 2 : ℝ) * ⟪e, p + q - (c + c)⟫) • e = p
      rw [mul_smul, ← h]
      module
    · convert hq using 1
      change c - (1 / 2 : ℝ) • (p - q) + ((1 / 2 : ℝ) * ⟪e, p + q - (c + c)⟫) • e = q
      rw [mul_smul, ← h]
      module

private lemma fib_mid (e c : E3) (K : Set E3) (x : E3) :
    fib e (mid e c K) x =
      {t | ∃ t₁ ∈ fib e K (c + x), ∃ t₂ ∈ fib e K (c - x), t = 0 + (t₁ - t₂) / 2} := by
  ext t
  constructor
  · rintro ⟨ρ, h₁, h₂⟩
    refine ⟨t + ρ, ?_, ρ - t, ?_, by ring⟩
    · change c + x + (t + ρ) • e ∈ K
      convert h₁ using 1
      module
    · change c - x + (ρ - t) • e ∈ K
      convert h₂ using 1
      module
  · rintro ⟨t₁, h₁, t₂, h₂, rfl⟩
    change c + x + t₁ • e ∈ K at h₁
    change c - x + t₂ • e ∈ K at h₂
    refine ⟨(t₁ + t₂) / 2, ?_, ?_⟩
    · convert h₁ using 1
      module
    · convert h₂ using 1
      module

/-- Central symmetry of the symmetral gives chords of equal lengths over reflected points. -/
private lemma fib_len_symm {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) {c : E3} (hc : ∀ z ∈ stein e K, c + c - z ∈ stein e K) (x : E3) :
    volume (fib e K (c + c - x)) = volume (fib e K x) := by
  have h1 : fib e (stein e K) (c + c - x) =
      (fun t : ℝ => -1 * t) ⁻¹' fib e (stein e K) x := by
    ext t
    change c + c - x + t • e ∈ stein e K ↔ x + (-1 * t) • e ∈ stein e K
    constructor
    · intro h
      have hh := hc _ h
      convert hh using 1
      module
    · intro h
      have hh := hc _ h
      convert hh using 1
      module
  rw [← vol_fib_stein he hK hKc (c + c - x), ← vol_fib_stein he hK hKc x, h1,
    Real.volume_preimage_mul_left (by norm_num)]
  simp

private lemma vol_mid (i : Fin 3) {K : Set E3} (hK : IsCompact K) (hKc : Convex ℝ K) {c : E3}
    (hlen : ∀ x, volume (fib (ax i) K (c + c - x)) = volume (fib (ax i) K x)) :
    volume (mid (ax i) c K) = volume K := by
  have hpre : IsClosed ((fun w : E3 => c + w) ⁻¹' K) := hK.isClosed.preimage (by fun_prop)
  rw [← measure_preimage_add volume c K]
  refine volume_eq_of_fib i (mid_compact (ax_self i) c hK).measurableSet hpre.measurableSet
    fun x => ?_
  rw [fib_mid]
  have h1 : fib (ax i) ((fun w : E3 => c + w) ⁻¹' K) x = fib (ax i) K (c + x) := by
    ext t
    change c + (x + t • ax i) ∈ K ↔ c + x + t • ax i ∈ K
    rw [add_assoc]
  rw [h1]
  refine vol_half_diff (fib_compact (ax_self i) hK _) (fib_convex hKc _)
    (fib_compact (ax_self i) hK _) (fib_convex hKc _) ?_ 0
  have h := hlen (c + x)
  rwa [show c + c - (c + x) = c - x by abel] at h

/-- With no room left in the half-difference body, every half-difference of two points of
the body comes from a pair of points with midpoint over the center. -/
private lemma star_of_symm (i : Fin 3) {K : Set E3} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hpos : 0 < volume K) (hD : volume (dbody K) ≤ volume K) {c : E3}
    (hlen : ∀ x, volume (fib (ax i) K (c + c - x)) = volume (fib (ax i) K x)) :
    ∀ p ∈ K, ∀ q ∈ K, ∃ ρ : ℝ, c + (1 / 2 : ℝ) • (p - q) + ρ • ax i ∈ K ∧
      c - (1 / 2 : ℝ) • (p - q) + ρ • ax i ∈ K := by
  have hv := vol_mid i hK hKc hlen
  have hsub := mid_subset_dbody (ax i) c K
  have hle : volume K ≤ volume (dbody K) := hv ▸ measure_mono hsub
  have key := subset_of_volume_le (mid_compact (ax_self i) c hK).isClosed (dbody_convex hKc) hsub
    (hpos.trans_le hle) (dbody_compact hK).measure_lt_top.ne (hD.trans hv.ge)
  intro p hp q hq
  exact key (mem_dbody.mpr ⟨p, hp, q, hq, rfl⟩)

/-! ### A bound by second differences of a concave function -/

private lemma tele_seq (F κ : ℕ → ℝ) (n : ℕ)
    (h1 : ∀ j < n, F (2 * j) - F (2 * j + 2) ≤ 2 * κ (2 * j + 1) - κ (2 * j) - κ (2 * j + 2))
    (h2 : ∀ j < n, κ (2 * j + 1) + κ (2 * j + 3) ≤ 2 * κ (2 * j + 2)) :
    F 0 - F (2 * n) ≤ (κ 1 - κ 0) - (κ (2 * n + 1) - κ (2 * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))
    have e1 := h1 n (by omega)
    have e2 := h2 n (by omega)
    have e3 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    have e4 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [e3, e4]
    linarith

private lemma tele {f k : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hmid : ∀ s s' : ℝ, s ∈ Icc (-ε) (1 + ε) → s' ∈ Icc (-ε) (1 + ε) →
      f s - f s' ≤ 2 * k ((s + s') / 2) - k s - k s')
    (hconc : ∀ s s' a b : ℝ, s ∈ Icc (-ε) (1 + ε) → s' ∈ Icc (-ε) (1 + ε) → 0 ≤ a → 0 ≤ b →
      a + b = 1 → a * k s + b * k s' ≤ k (a * s + b * s')) :
    f 0 ≤ f 1 := by
  by_contra hlt
  have hγ : 0 < f 0 - f 1 := by linarith [not_le.mp hlt]
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (1 / ε) (((k 0 - k (-ε)) + (k 1 - k (1 + ε))) / (ε * (f 0 - f 1))))
  have hn1 : 1 / ε < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : ((k 0 - k (-ε)) + (k 1 - k (1 + ε))) / (ε * (f 0 - f 1)) < n :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn1
  have hnε : 1 < n * ε := (div_lt_iff₀ hε).mp hn1
  have hC : (k 0 - k (-ε)) + (k 1 - k (1 + ε)) < n * (ε * (f 0 - f 1)) :=
    (div_lt_iff₀ (by positivity)).mp hn2
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * n) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have h2nδ : 2 * n * δ = 1 := by rw [hδ]; field_simp
  have hδε : δ < ε := by
    by_contra hcon
    nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr (not_lt.mp hcon))]
  have hlast : (2 * (n : ℝ) + 1) * δ = 1 + δ := by linear_combination h2nδ
  have hdom : ∀ m : ℕ, m ≤ 2 * n + 1 → (m : ℝ) * δ ∈ Icc (-ε) (1 + ε) := by
    intro m hm
    have hm' : (m : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hm
    constructor
    · have : 0 ≤ (m : ℝ) * δ := by positivity
      linarith
    · have : (m : ℝ) * δ ≤ (2 * n + 1) * δ := mul_le_mul_of_nonneg_right hm' hδpos.le
      linarith
  have key := tele_seq (fun m => f ((m : ℝ) * δ)) (fun m => k ((m : ℝ) * δ)) n
    (fun j hj => by
      have h := hmid (((2 * j : ℕ) : ℝ) * δ) (((2 * j + 2 : ℕ) : ℝ) * δ)
        (hdom _ (by omega)) (hdom _ (by omega))
      have e : (((2 * j : ℕ) : ℝ) * δ + ((2 * j + 2 : ℕ) : ℝ) * δ) / 2 =
          ((2 * j + 1 : ℕ) : ℝ) * δ := by
        push_cast
        ring
      rw [e] at h
      exact h)
    (fun j hj => by
      have h := hconc (((2 * j + 1 : ℕ) : ℝ) * δ) (((2 * j + 3 : ℕ) : ℝ) * δ) (1 / 2) (1 / 2)
        (hdom _ (by omega)) (hdom _ (by omega)) (by norm_num) (by norm_num) (by norm_num)
      have e : (1 / 2 : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * δ) + 1 / 2 * (((2 * j + 3 : ℕ) : ℝ) * δ) =
          ((2 * j + 2 : ℕ) : ℝ) * δ := by
        push_cast
        ring
      rw [e] at h
      change k (((2 * j + 1 : ℕ) : ℝ) * δ) + k (((2 * j + 3 : ℕ) : ℝ) * δ) ≤
        2 * k (((2 * j + 2 : ℕ) : ℝ) * δ)
      linarith)
  have a0 : ((0 : ℕ) : ℝ) * δ = 0 := by simp
  have a1 : ((1 : ℕ) : ℝ) * δ = δ := by simp
  have a2 : ((2 * n : ℕ) : ℝ) * δ = 1 := by
    push_cast
    exact h2nδ
  have a3 : ((2 * n + 1 : ℕ) : ℝ) * δ = 1 + δ := by
    push_cast
    exact hlast
  simp only [a0, a1, a2, a3] at key
  have i1 := hconc δ (-ε) (ε / (ε + δ)) (δ / (ε + δ))
    ⟨by linarith, by linarith⟩ ⟨le_refl _, by linarith⟩ (by positivity) (by positivity)
    (by field_simp)
  have e1 : ε / (ε + δ) * δ + δ / (ε + δ) * -ε = 0 := by
    field_simp
    ring
  rw [e1, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_iff₀ (by positivity)] at i1
  have i2 := hconc 1 (1 + ε) ((ε - δ) / ε) (δ / ε)
    ⟨by linarith, by linarith⟩ ⟨by linarith, le_refl _⟩ (div_nonneg (by linarith) hε.le)
    (by positivity) (by field_simp; ring)
  have e2 : (ε - δ) / ε * 1 + δ / ε * (1 + ε) = 1 + δ := by
    field_simp
    ring
  rw [e2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hε] at i2
  have hprod : δ * ((k 0 - k (-ε)) + (k 1 - k (1 + ε))) < δ * (n * (ε * (f 0 - f 1))) :=
    mul_lt_mul_of_pos_left hC hδpos
  have hhalf : δ * (n * (ε * (f 0 - f 1))) = ε * (f 0 - f 1) / 2 := by
    linear_combination (ε * (f 0 - f 1) / 2) * h2nδ
  have hεγ : 0 < ε * (f 0 - f 1) := mul_pos hε hγ
  nlinarith

/-! ### Tops and bottoms of the chords -/

private noncomputable def top (e : E3) (K : Set E3) (x : E3) : ℝ := sSup (fib e K x)

private noncomputable def bot (e : E3) (K : Set E3) (x : E3) : ℝ := sInf (fib e K x)

private lemma le_top' {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    {x : E3} {t : ℝ} (h : x + t • e ∈ K) : t ≤ top e K x :=
  le_csSup (fib_compact he hK x).bddAbove h

private lemma bot_le' {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    {x : E3} {t : ℝ} (h : x + t • e ∈ K) : bot e K x ≤ t :=
  csInf_le (fib_compact he hK x).bddBelow h

private lemma top_mem {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    {x : E3} (h : (fib e K x).Nonempty) : x + top e K x • e ∈ K :=
  (fib_compact he hK x).sSup_mem h

private lemma bot_mem {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    {x : E3} (h : (fib e K x).Nonempty) : x + bot e K x • e ∈ K :=
  (fib_compact he hK x).sInf_mem h

private lemma fib_nonempty_combo {e : E3} {K : Set E3} (hKc : Convex ℝ K) {x y : E3}
    (hx : (fib e K x).Nonempty) (hy : (fib e K y).Nonempty) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : (fib e K (a • x + b • y)).Nonempty := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨s, hs⟩ := hy
  refine ⟨a * t + b * s, ?_⟩
  have h := hKc (show x + t • e ∈ K from ht) (show y + s • e ∈ K from hs) ha hb hab
  change a • x + b • y + (a * t + b * s) • e ∈ K
  convert h using 1
  module

private lemma top_concave {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) {x y : E3} (hx : (fib e K x).Nonempty) (hy : (fib e K y).Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * top e K x + b * top e K y ≤ top e K (a • x + b • y) := by
  apply le_top' he hK
  have h := hKc (top_mem he hK hx) (top_mem he hK hy) ha hb hab
  convert h using 1
  module

private lemma bot_convex {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) {x y : E3} (hx : (fib e K x).Nonempty) (hy : (fib e K y).Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    bot e K (a • x + b • y) ≤ a * bot e K x + b * bot e K y := by
  apply bot_le' he hK
  have h := hKc (bot_mem he hK hx) (bot_mem he hK hy) ha hb hab
  convert h using 1
  module

/-- The points over which both the chord and the chord over the reflected point exist. -/
private def zdom (e c : E3) (K : Set E3) : Set E3 :=
  {z | (fib e K (c + z)).Nonempty ∧ (fib e K (c - z)).Nonempty}

private noncomputable def phi (e c : E3) (K : Set E3) (z : E3) : ℝ :=
  top e K (c + z) + bot e K (c - z)

private noncomputable def psi (e c : E3) (K : Set E3) (z : E3) : ℝ :=
  top e K (c + z) - bot e K (c - z)

private lemma combo_add {c z z' : E3} {a b : ℝ} (hab : a + b = 1) :
    a • (c + z) + b • (c + z') = c + (a • z + b • z') := by
  have h : a • (c + z) + b • (c + z') = (a + b) • c + (a • z + b • z') := by module
  rw [h, hab, one_smul]

private lemma combo_sub {c z z' : E3} {a b : ℝ} (hab : a + b = 1) :
    a • (c - z) + b • (c - z') = c - (a • z + b • z') := by
  have h : a • (c - z) + b • (c - z') = (a + b) • c - (a • z + b • z') := by module
  rw [h, hab, one_smul]

private lemma zdom_convex {e c : E3} {K : Set E3} (hKc : Convex ℝ K) :
    Convex ℝ (zdom e c K) := by
  rintro z ⟨h1, h2⟩ z' ⟨h1', h2'⟩ a b ha hb hab
  constructor
  · have h := fib_nonempty_combo hKc h1 h1' ha hb hab
    rwa [combo_add hab] at h
  · have h := fib_nonempty_combo hKc h2 h2' ha hb hab
    rwa [combo_sub hab] at h

private lemma psi_concave {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) {c z z' : E3} (hz : z ∈ zdom e c K) (hz' : z' ∈ zdom e c K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * psi e c K z + b * psi e c K z' ≤ psi e c K (a • z + b • z') := by
  have h1 := top_concave he hK hKc hz.1 hz'.1 ha hb hab
  have h2 := bot_convex he hK hKc hz.2 hz'.2 ha hb hab
  rw [combo_add hab] at h1
  rw [combo_sub hab] at h2
  unfold psi
  linarith

private lemma phi_psi_mid {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    {c : E3}
    (hstar : ∀ p ∈ K, ∀ q ∈ K, ∃ ρ : ℝ,
      c + (1 / 2 : ℝ) • (p - q) + ρ • e ∈ K ∧ c - (1 / 2 : ℝ) • (p - q) + ρ • e ∈ K)
    {z₁ z₂ : E3} (h₁ : z₁ ∈ zdom e c K) (h₂ : z₂ ∈ zdom e c K) :
    phi e c K z₁ - phi e c K z₂ ≤
      2 * psi e c K ((1 / 2 : ℝ) • (z₁ + z₂)) - psi e c K z₁ - psi e c K z₂ := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := hstar _ (top_mem he hK h₁.1) _ (bot_mem he hK h₂.2)
  have e₁ : c + (1 / 2 : ℝ) • (c + z₁ + top e K (c + z₁) • e - (c - z₂ + bot e K (c - z₂) • e))
      + ρ • e = c + (1 / 2 : ℝ) • (z₁ + z₂) +
        ((top e K (c + z₁) - bot e K (c - z₂)) / 2 + ρ) • e := by module
  have e₂ : c - (1 / 2 : ℝ) • (c + z₁ + top e K (c + z₁) • e - (c - z₂ + bot e K (c - z₂) • e))
      + ρ • e = c - (1 / 2 : ℝ) • (z₁ + z₂) +
        (ρ - (top e K (c + z₁) - bot e K (c - z₂)) / 2) • e := by module
  rw [e₁] at hρ₁
  rw [e₂] at hρ₂
  have t1 := le_top' he hK hρ₁
  have t2 := bot_le' he hK hρ₂
  unfold phi psi
  linarith

private lemma phi_le {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) {c : E3}
    (hstar : ∀ p ∈ K, ∀ q ∈ K, ∃ ρ : ℝ,
      c + (1 / 2 : ℝ) • (p - q) + ρ • e ∈ K ∧ c - (1 / 2 : ℝ) • (p - q) + ρ • e ∈ K)
    {z₁ z₂ : E3} (h₁ : z₁ ∈ interior (zdom e c K)) (h₂ : z₂ ∈ interior (zdom e c K)) :
    phi e c K z₁ ≤ phi e c K z₂ := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ → E3, ∀ s, L s = z₁ + s • (z₂ - z₁) := ⟨_, fun _ => rfl⟩
  have hLc : Continuous L := by
    have : L = fun s : ℝ => z₁ + s • (z₂ - z₁) := funext hL
    rw [this]
    fun_prop
  have hU : IsOpen (L ⁻¹' interior (zdom e c K)) := isOpen_interior.preimage hLc
  have hL0 : L 0 = z₁ := by rw [hL, zero_smul, add_zero]
  have hL1 : L 1 = z₂ := by rw [hL, one_smul]; abel
  have h0 : (0 : ℝ) ∈ L ⁻¹' interior (zdom e c K) := by
    change L 0 ∈ interior (zdom e c K)
    rw [hL0]
    exact h₁
  have h1 : (1 : ℝ) ∈ L ⁻¹' interior (zdom e c K) := by
    change L 1 ∈ interior (zdom e c K)
    rw [hL1]
    exact h₂
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hU 1 h1
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min r₀ r₁ / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    positivity
  have hε0 : ε < r₀ := by
    have := min_le_left r₀ r₁
    linarith
  have hε1 : ε < r₁ := by
    have := min_le_right r₀ r₁
    linarith
  have hm0 : L (-ε) ∈ zdom e c K := interior_subset (hb₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    exact hε0))
  have hm1 : L (1 + ε) ∈ zdom e c K := interior_subset (hb₁ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
    exact hε1))
  have hcombo : ∀ s s' a b : ℝ, a + b = 1 → a • L s + b • L s' = L (a * s + b * s') := by
    intro s s' a b hab
    obtain rfl : b = 1 - a := by linarith
    rw [hL, hL, hL]
    module
  have hconvS : Convex ℝ (L ⁻¹' zdom e c K) := by
    intro s hs s' hs' a b ha hb hab
    have h := zdom_convex hKc hs hs' ha hb hab
    rw [hcombo s s' a b hab] at h
    exact h
  have hdom : ∀ s ∈ Icc (-ε) (1 + ε), L s ∈ zdom e c K := fun s hs =>
    hconvS.ordConnected.out hm0 hm1 hs
  have key := tele (f := fun s => phi e c K (L s)) (k := fun s => psi e c K (L s)) hε
    (fun s s' hs hs' => by
      have h := phi_psi_mid he hK hstar (hdom s hs) (hdom s' hs')
      have e1 : (1 / 2 : ℝ) • (L s + L s') = L ((s + s') / 2) := by
        rw [hL, hL, hL]
        module
      rw [e1] at h
      exact h)
    (fun s s' a b hs hs' ha hb hab => by
      have h := psi_concave he hK hKc (hdom s hs) (hdom s' hs') ha hb hab
      rw [hcombo s s' a b hab] at h
      exact h)
  change phi e c K (L 0) ≤ phi e c K (L 1) at key
  rwa [hL0, hL1] at key

/-- The step back: equal chord lengths over reflected points and no room in the
half-difference body give central symmetry. -/
private lemma sym_of_star {e : E3} (he : ⟪e, e⟫ = (1 : ℝ)) {K : Set E3} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hint : (interior K).Nonempty) {c : E3}
    (hlen : ∀ x, volume (fib e K (c + c - x)) = volume (fib e K x))
    (hstar : ∀ p ∈ K, ∀ q ∈ K, ∃ ρ : ℝ,
      c + (1 / 2 : ℝ) • (p - q) + ρ • e ∈ K ∧ c - (1 / 2 : ℝ) • (p - q) + ρ • e ∈ K) :
    ∃ c' : E3, ∀ z ∈ K, c' + c' - z ∈ K := by
  have hfibpos : ∀ x ∈ interior K, 0 < volume (fib e K x) := by
    intro x hx
    have ho : IsOpen (fib e (interior K) x) :=
      isOpen_interior.preimage (f := fun t : ℝ => x + t • e) (by fun_prop)
    have h0 : (0 : ℝ) ∈ fib e (interior K) x := by
      change x + (0 : ℝ) • e ∈ interior K
      rwa [zero_smul, add_zero]
    have hsub : fib e (interior K) x ⊆ fib e K x := fun t ht =>
      (interior_subset (show x + t • e ∈ interior K from ht) : x + t • e ∈ K)
    exact (ho.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono hsub)
  have hW1 : {z : E3 | c + z ∈ interior K} ⊆ interior (zdom e c K) := by
    refine interior_maximal ?_ (isOpen_interior.preimage (f := fun z : E3 => c + z) (by fun_prop))
    intro z hz
    refine ⟨⟨0, ?_⟩, ?_⟩
    · change c + z + (0 : ℝ) • e ∈ K
      rw [zero_smul, add_zero]
      exact interior_subset hz
    · have h := hlen (c + z)
      rw [show c + c - (c + z) = c - z by abel] at h
      exact nonempty_of_measure_ne_zero (h ▸ (hfibpos _ hz).ne')
  have hW2 : {z : E3 | c - z ∈ interior K} ⊆ interior (zdom e c K) := by
    refine interior_maximal ?_ (isOpen_interior.preimage (f := fun z : E3 => c - z) (by fun_prop))
    intro z hz
    refine ⟨?_, ⟨0, ?_⟩⟩
    · have h := hlen (c - z)
      rw [show c + c - (c - z) = c + z by abel] at h
      exact nonempty_of_measure_ne_zero (h ▸ (hfibpos _ hz).ne')
    · change c - z + (0 : ℝ) • e ∈ K
      rw [zero_smul, add_zero]
      exact interior_subset hz
  obtain ⟨p₀, hp₀⟩ := hint
  have hz₀ : p₀ - c ∈ interior (zdom e c K) := hW1 (by
    change c + (p₀ - c) ∈ interior K
    rwa [show c + (p₀ - c) = p₀ by abel])
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = phi e c K (p₀ - c) := ⟨_, rfl⟩
  have hφ : ∀ z ∈ interior (zdom e c K), phi e c K z = σ := fun z hz =>
    hσ ▸ le_antisymm (phi_le he hK hKc hstar hz hz₀) (phi_le he hK hKc hstar hz₀ hz)
  have hmain : interior K ⊆ {p : E3 | c + c - p + σ • e ∈ K} := by
    intro p hp
    have h1 : p - c ∈ interior (zdom e c K) := hW1 (by
      change c + (p - c) ∈ interior K
      rwa [show c + (p - c) = p by abel])
    have h2 : c - p ∈ interior (zdom e c K) := hW2 (by
      change c - (c - p) ∈ interior K
      rwa [show c - (c - p) = p by abel])
    have e1 := hφ _ h1
    have e2 := hφ _ h2
    unfold phi at e1 e2
    rw [show c + (p - c) = p by abel, show c - (p - c) = c + c - p by abel] at e1
    rw [show c + (c - p) = c + c - p by abel, show c - (c - p) = p by abel] at e2
    have hpK : p + (0 : ℝ) • e ∈ K := by
      rw [zero_smul, add_zero]
      exact interior_subset hp
    have t0 := le_top' he hK hpK
    have b0 := bot_le' he hK hpK
    have hne : (fib e K (c + c - p)).Nonempty := by
      have h := (interior_subset h1 : p - c ∈ zdom e c K).2
      rwa [show c - (p - c) = c + c - p by abel] at h
    exact (fib_convex hKc _).ordConnected.out (bot_mem he hK hne) (top_mem he hK hne)
      ⟨by linarith, by linarith⟩
  refine ⟨c + (σ / 2) • e, fun z hz => ?_⟩
  have hcl : IsClosed {p : E3 | c + c - p + σ • e ∈ K} :=
    hK.isClosed.preimage (f := fun p : E3 => c + c - p + σ • e) (by fun_prop)
  have hz' : z ∈ closure (interior K) := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior ⟨p₀, hp₀⟩]
    exact subset_closure hz
  have h : c + c - z + σ • e ∈ K := closure_minimal hmain hcl hz'
  convert h using 1
  module

private lemma backward (i : Fin 3) {K : Set E3} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hpos : 0 < volume K) (hD : volume (dbody K) ≤ volume K) {c : E3}
    (hc : ∀ z ∈ stein (ax i) K, c + c - z ∈ stein (ax i) K) :
    ∃ c' : E3, ∀ z ∈ K, c' + c' - z ∈ K := by
  have hlen := fib_len_symm (ax_self i) hK hKc hc
  exact sym_of_star (ax_self i) hK hKc (interior_nonempty_of_pos hKc hpos) hlen
    (star_of_symm i hK hKc hpos hD hlen)

/-! ### The three steps -/

private lemma symmetric_of_volume_le {K : Set E3} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hpos : 0 < volume K) (hD : volume (dbody K) ≤ volume K) :
    ∃ c : E3, ∀ z ∈ K, c + c - z ∈ K := by
  have c1 : IsCompact (stein (ax 0) K) := stein_compact (ax_self 0) hK
  have v1 : Convex ℝ (stein (ax 0) K) := stein_convex hKc
  have e1 : volume (stein (ax 0) K) = volume K := vol_stein 0 hK hKc
  have d1 : volume (dbody (stein (ax 0) K)) ≤ volume (stein (ax 0) K) := by
    rw [e1]
    exact (vol_dbody_stein_le 0 hK hKc).trans hD
  have c2 : IsCompact (stein (ax 1) (stein (ax 0) K)) := stein_compact (ax_self 1) c1
  have v2 : Convex ℝ (stein (ax 1) (stein (ax 0) K)) := stein_convex v1
  have e2 : volume (stein (ax 1) (stein (ax 0) K)) = volume (stein (ax 0) K) :=
    vol_stein 1 c1 v1
  have d2 : volume (dbody (stein (ax 1) (stein (ax 0) K))) ≤
      volume (stein (ax 1) (stein (ax 0) K)) := by
    rw [e2]
    exact (vol_dbody_stein_le 1 c1 v1).trans d1
  have s0 : evenAlong (ax 0) (stein (ax 2) (stein (ax 1) (stein (ax 0) K))) :=
    stein_even_of_orth (ax_orth (by decide)) (stein_even_of_orth (ax_orth (by decide))
      (stein_even (ax_self 0) K))
  have s1 : evenAlong (ax 1) (stein (ax 2) (stein (ax 1) (stein (ax 0) K))) :=
    stein_even_of_orth (ax_orth (by decide)) (stein_even (ax_self 1) _)
  have s2 : evenAlong (ax 2) (stein (ax 2) (stein (ax 1) (stein (ax 0) K))) :=
    stein_even (ax_self 2) _
  have h3 : ∀ z ∈ stein (ax 2) (stein (ax 1) (stein (ax 0) K)),
      (0 : E3) + 0 - z ∈ stein (ax 2) (stein (ax 1) (stein (ax 0) K)) := by
    intro z hz
    rw [add_zero, zero_sub]
    exact neg_mem_of_even s0 s1 s2 z hz
  obtain ⟨c₂, hc₂⟩ := backward 2 c2 v2 (by rw [e2, e1]; exact hpos) d2 h3
  obtain ⟨c₁, hc₁⟩ := backward 1 c1 v1 (by rw [e1]; exact hpos) d1 hc₂
  exact backward 0 hK hKc hpos hD hc₁

private def CSym (P : Set E3) : Prop :=
  ∃ c : E3, ∀ x ∈ P, c + c - x ∈ P

private def H1' : Prop :=
  ∀ S : Finset E3, let P := convexHull ℝ (S : Set E3)
    (interior P).Nonempty → volume ((1 / 2 : ℝ) • (P - P)) ≤ volume P → CSym P

private theorem h1' : H1' := by
  intro S P hint hvol
  exact symmetric_of_volume_le (S.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)
    ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)) hvol

end OMA.BMEq

open OMA.BMEq in
theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1.H1 := h1'
