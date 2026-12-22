import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1

/-!
The zone step for a three-dimensional polytope whose proper exposed faces are all
centrally symmetric. The segments are half the edge vectors, one for each edge
direction, and the exceptional lines are the normals of the planes through three
points of the finite set.

A normal outside these lines exposes a segment of the hull between two points of
the set. Along a line of normals that avoids zero, the face of the exposed face
selected by the direction of the line keeps the same set of differences. Near any
normal the nearby faces are the two opposite faces of the current one, which the
central symmetry exchanges, so the set of differences is locally constant. One or
two such lines join any two normals orthogonal to an edge. Parallel edges therefore
have equal edge vectors up to sign, and every generic normal orthogonal to an edge
exposes a translate of that edge.

hull_inner_le is copied from wp-in-parallelohedron.R1.H1.R1.H2.R1.H2.R1.lean, and
eventually_maxPts adapts eventually_support_active of the same file.
-/

open Set Module Filter
open scoped BigOperators Pointwise Topology RealInnerProductSpace

namespace OMA.ZoneStep

private abbrev Sp := EuclideanSpace ℝ (Fin 3)

private def CS (P : Set Sp) : Prop :=
  ∃ c : Sp, ∀ x ∈ P, c + c - x ∈ P

private def expF (P : Set Sp) (f : Sp) : Set Sp :=
  {x ∈ P | ∀ y ∈ P, ⟪f, y⟫ ≤ ⟪f, x⟫}

private def FW (S : Finset Sp) {m : ℕ} (u : Fin m → Sp) (f : Sp) : Prop :=
  ∀ g : Sp,
    let F := expF (convexHull ℝ (S : Set Sp)) f
    ∃ a b : Sp, a ∈ S ∧ a ∈ F ∧ b ∈ F ∧
      (∀ x ∈ F, ⟪g, b⟫ ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ ⟪g, a⟫) ∧
      ⟪g, a⟫ - ⟪g, b⟫ = 2 * ∑ i, if ⟪f, u i⟫ = 0 then |⟪g, u i⟫| else 0

private def H3' : Prop :=
  ∀ S : Finset Sp,
    (interior (convexHull ℝ (S : Set Sp))).Nonempty →
    (∀ f : Sp, f ≠ 0 → CS (expF (convexHull ℝ (S : Set Sp)) f)) →
    ∃ (m : ℕ) (u : Fin m → Sp) (B : Finset (Submodule ℝ Sp)),
      ⊥ ∈ B ∧ (∀ L ∈ B, finrank ℝ L ≤ 1) ∧
      ∀ f : Sp, (∀ L ∈ B, f ∉ L) → FW S u f

/-! ### Exposed faces of arbitrary sets -/

private lemma expF_inner_eq {P : Set Sp} {f x y : Sp} (hx : x ∈ expF P f) (hy : y ∈ expF P f) :
    ⟪f, x⟫ = ⟪f, y⟫ :=
  le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

/-- A functional that is constant on the set exposes the whole set. -/
private lemma expF_of_const {K : Set Sp} {d : Sp} (h : ∀ x ∈ K, ∀ y ∈ K, ⟪d, x⟫ = ⟪d, y⟫) :
    expF K d = K := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y hy => (h y hy x hx).le⟩⟩

/-- Adding a functional that is constant on the set does not change the exposed face. -/
private lemma expF_add_const {K : Set Sp} {f h : Sp}
    (hc : ∀ x ∈ K, ∀ y ∈ K, ⟪f, x⟫ = ⟪f, y⟫) : expF K (f + h) = expF K h := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := hm y hy
    have h2 := hc x hx y hy
    simp only [inner_add_left] at h1
    linarith
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := hm y hy
    have h2 := hc x hx y hy
    simp only [inner_add_left]
    linarith

private lemma expF_smul_pos {K : Set Sp} {h : Sp} {s : ℝ} (hs : 0 < s) :
    expF K (s • h) = expF K h := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := hm y hy
    simp only [real_inner_smul_left] at h1
    exact le_of_mul_le_mul_left h1 hs
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun y hy => ?_⟩
    simp only [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hm y hy) hs.le

private lemma expF_convex {K : Set Sp} (hK : Convex ℝ K) (f : Sp) : Convex ℝ (expF K f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  have h1 := hx.2 z hz
  have h2 := hy.2 z hz
  simp only [inner_add_right, real_inner_smul_right]
  calc ⟪f, z⟫ = a * ⟪f, z⟫ + b * ⟪f, z⟫ := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪f, x⟫ + b * ⟪f, y⟫ :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- The set of differences of two points of a set. -/
private def diffSet (K : Set Sp) : Set Sp := {z | ∃ x ∈ K, ∃ y ∈ K, z = x - y}

/-- Opposite exposed faces of a centrally symmetric set have the same differences. -/
private lemma diff_opposite {E : Set Sp} (hE : CS E) (d : Sp) :
    diffSet (expF E (-d)) = diffSet (expF E d) := by
  obtain ⟨c, hc⟩ := hE
  have key : ∀ h : Sp, ∀ x ∈ expF E h, c + c - x ∈ expF E (-h) := by
    intro h x hx
    refine ⟨hc x hx.1, fun y hy => ?_⟩
    have h1 := hx.2 _ (hc y hy)
    simp only [inner_neg_left, inner_sub_right, inner_add_right] at h1 ⊢
    linarith
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' := key (-d) x hx
    have hy' := key (-d) y hy
    rw [neg_neg] at hx' hy'
    exact ⟨_, hy', _, hx', by abel⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, key d y hy, _, key d x hx, by abel⟩

/-! ### Maximizers in a finite set -/

open Classical in
/-- The points of a finite set maximizing the inner product with a normal. -/
private noncomputable def maxPts (T : Finset Sp) (f : Sp) : Finset Sp :=
  T.filter fun x => ∀ y ∈ T, ⟪f, y⟫ ≤ ⟪f, x⟫

private lemma mem_maxPts {T : Finset Sp} {f x : Sp} :
    x ∈ maxPts T f ↔ x ∈ T ∧ ∀ y ∈ T, ⟪f, y⟫ ≤ ⟪f, x⟫ := by
  classical
  simp [maxPts]

private lemma maxPts_inner_eq {T : Finset Sp} {f x y : Sp} (hx : x ∈ maxPts T f)
    (hy : y ∈ maxPts T f) : ⟪f, x⟫ = ⟪f, y⟫ :=
  le_antisymm ((mem_maxPts.1 hy).2 x (mem_maxPts.1 hx).1)
    ((mem_maxPts.1 hx).2 y (mem_maxPts.1 hy).1)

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

/-- Near a normal, the maximizers are the maximizers within the old maximizers. -/
private lemma eventually_maxPts (S : Finset Sp) (f : Sp) :
    ∀ᶠ g in 𝓝 f, maxPts S g = maxPts (maxPts S f) g := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine Eventually.of_forall fun g => ?_
    ext x
    simp [mem_maxPts]
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun x => ⟪f, x⟫) hS
  have hpt : p ∈ maxPts S f := mem_maxPts.2 ⟨hp, hmax⟩
  have he (x : Sp) (hx : x ∈ S) : ∀ᶠ g in 𝓝 f, x ∈ maxPts S f ∨ ⟪g, x⟫ < ⟪g, p⟫ := by
    by_cases hxf : x ∈ maxPts S f
    · exact Eventually.of_forall fun _ => Or.inl hxf
    have hlt : ⟪f, x⟫ < ⟪f, p⟫ := lt_of_le_of_ne (hmax x hx) fun hh =>
      hxf (mem_maxPts.2 ⟨hx, fun y hy => hh ▸ hmax y hy⟩)
    exact ((continuous_id.inner continuous_const).continuousAt.eventually_lt
      (continuous_id.inner continuous_const).continuousAt hlt).mono fun _ hg => Or.inr hg
  filter_upwards [(eventually_all_finset S).2 he] with g hg
  ext x
  constructor
  · intro hx
    obtain ⟨hxS, hm⟩ := mem_maxPts.1 hx
    have hxf : x ∈ maxPts S f := by
      rcases hg x hxS with h | h
      · exact h
      · exact absurd (hm p hp) (not_le.2 h)
    exact mem_maxPts.2 ⟨hxf, fun y hy => hm y (mem_maxPts.1 hy).1⟩
  · intro hx
    obtain ⟨hxf, hm⟩ := mem_maxPts.1 hx
    refine mem_maxPts.2 ⟨(mem_maxPts.1 hxf).1, fun y hy => ?_⟩
    rcases hg y hy with h | h
    · exact hm y h
    · exact h.le.trans (hm p hpt)

private lemma eventually_expF (S : Finset Sp) (f : Sp) :
    ∀ᶠ g in 𝓝 f, expF (convexHull ℝ (S : Set Sp)) g =
      expF (expF (convexHull ℝ (S : Set Sp)) f) g := by
  filter_upwards [eventually_maxPts S f] with g hg
  rw [expF_hull S g, expF_hull S f, expF_hull (maxPts S f) g, hg]

/-! ### The zone invariant -/

/-- Along a line of normals avoiding zero, the faces selected by the direction of the
line keep the same set of differences. -/
private lemma zone (S : Finset Sp)
    (hs : ∀ f : Sp, f ≠ 0 → CS (expF (convexHull ℝ (S : Set Sp)) f))
    (f₀ d : Sp) (hne : ∀ t : ℝ, f₀ + t • d ≠ 0) (t : ℝ) :
    diffSet (expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) d) =
      diffSet (expF (expF (convexHull ℝ (S : Set Sp)) f₀) d) := by
  let W : ℝ → Set Sp :=
    fun t => diffSet (expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) d)
  have hW : IsLocallyConstant W := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hcont : Continuous fun t' : ℝ => f₀ + t' • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev := hcont.continuousAt.eventually (eventually_expF S (f₀ + t • d))
    filter_upwards [hev] with t' ht'
    change diffSet (expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t' • d)) d) =
      diffSet (expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) d)
    have hconst : ∀ x ∈ expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d),
        ∀ y ∈ expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d),
        ⟪f₀ + t • d, x⟫ = ⟪f₀ + t • d, y⟫ := fun x hx y hy => expF_inner_eq hx hy
    have hsplit : f₀ + t' • d = (f₀ + t • d) + (t' - t) • d := by module
    rw [ht', hsplit, expF_add_const hconst]
    rcases lt_trichotomy (t' - t) 0 with h | h | h
    · have hneg : (t' - t) • d = (-(t' - t)) • (-d) := by module
      rw [hneg, expF_smul_pos (neg_pos.2 h)]
      have hc : ∀ x ∈ expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) (-d),
          ∀ y ∈ expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) (-d),
          ⟪d, x⟫ = ⟪d, y⟫ := by
        intro x hx y hy
        have := expF_inner_eq hx hy
        simp only [inner_neg_left] at this
        linarith
      rw [expF_of_const hc]
      exact diff_opposite (hs _ (hne t)) d
    · rw [h, zero_smul]
      have hc : ∀ x ∈ expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d),
          ∀ y ∈ expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d),
          ⟪(0 : Sp), x⟫ = ⟪(0 : Sp), y⟫ := by
        intro x _ y _
        simp
      rw [expF_of_const hc]
    · rw [expF_smul_pos h]
      have hc : ∀ x ∈ expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) d,
          ∀ y ∈ expF (expF (convexHull ℝ (S : Set Sp)) (f₀ + t • d)) d,
          ⟪d, x⟫ = ⟪d, y⟫ := fun x hx y hy => expF_inner_eq hx hy
      rw [expF_of_const hc]
  have h := hW.apply_eq_of_preconnectedSpace t 0
  simpa [W] using h

/-! ### Segments -/

private lemma mem_seg {p q x : Sp} (hx : x ∈ segment ℝ p q) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = p + s • (q - p) := by
  rw [segment_eq_image'] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, hs.1, hs.2, rfl⟩

private lemma seg_const {p q d : Sp} (hd : ⟪d, q - p⟫ = 0) :
    ∀ x ∈ segment ℝ p q, ∀ y ∈ segment ℝ p q, ⟪d, x⟫ = ⟪d, y⟫ := by
  intro x hx y hy
  obtain ⟨s, -, -, rfl⟩ := mem_seg hx
  obtain ⟨r, -, -, rfl⟩ := mem_seg hy
  simp only [inner_add_right, real_inner_smul_right, hd, mul_zero]

private lemma diff_seg {p q z : Sp} (hz : z ∈ diffSet (segment ℝ p q)) :
    ∃ s : ℝ, |s| ≤ 1 ∧ z = s • (q - p) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg hx
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_seg hy
  refine ⟨s - r, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  module

private lemma expF_eq_segment {S : Finset Sp} {f p q : Sp} (hp : p ∈ maxPts S f)
    (hq : q ∈ maxPts S f) (h : ∀ x ∈ maxPts S f, x ∈ segment ℝ p q) :
    expF (convexHull ℝ (S : Set Sp)) f = segment ℝ p q := by
  rw [expF_hull]
  apply Subset.antisymm
  · exact convexHull_min (fun x hx => h x hx) (convex_segment p q)
  · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hp)
      (subset_convexHull ℝ _ hq)

/-- Two segments, one of whose faces has the differences of the other, have the same
edge vector up to sign. -/
private lemma seg_match {p q a b d : Sp} (hab : a ≠ b) (hd : ⟪d, a - b⟫ = 0)
    (h : diffSet (expF (segment ℝ p q) d) = diffSet (segment ℝ b a)) :
    q - p = a - b ∨ p - q = a - b := by
  have hba : a - b ∈ diffSet (segment ℝ b a) :=
    ⟨a, right_mem_segment ℝ b a, b, left_mem_segment ℝ b a, rfl⟩
  rw [← h] at hba
  obtain ⟨x, hx, y, hy, hxy⟩ := hba
  obtain ⟨s, hs, hsz⟩ := diff_seg (p := p) (q := q) ⟨x, hx.1, y, hy.1, hxy⟩
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hsz
    exact hne hsz
  have hdq : ⟪d, q - p⟫ = 0 := by
    have h1 : ⟪d, a - b⟫ = s * ⟪d, q - p⟫ := by rw [hsz, real_inner_smul_right]
    rw [hd] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact absurd h2 hs0
    · exact h2
  rw [expF_of_const (seg_const hdq)] at h
  have hqp : q - p ∈ diffSet (segment ℝ p q) :=
    ⟨q, right_mem_segment ℝ p q, p, left_mem_segment ℝ p q, rfl⟩
  rw [h] at hqp
  obtain ⟨r, hr, hrz⟩ := diff_seg hqp
  have hsr : s * r = 1 := by
    have h1 : (1 - s * r) • (a - b) = 0 := by
      have h2 : a - b = (s * r) • (a - b) := by
        conv_lhs => rw [hsz, hrz, smul_smul]
      rw [sub_smul, one_smul, ← h2, sub_self]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd h2 hne
  have hr1 : r * r = 1 := by
    have h1 := abs_le.1 hs
    have h2 := abs_le.1 hr
    nlinarith [mul_self_nonneg (s - r), mul_self_nonneg (s + r)]
  rcases mul_self_eq_one_iff.1 hr1 with h1 | h1
  · left
    rw [hrz, h1, one_smul]
  · right
    rw [← neg_sub q p, hrz, h1, neg_smul, one_smul, neg_neg]

/-! ### Linear algebra in dimension three -/

private lemma exists_orthogonal (e f : Sp) : ∃ n : Sp, n ≠ 0 ∧ ⟪n, e⟫ = 0 ∧ ⟪n, f⟫ = 0 := by
  classical
  let K : Submodule ℝ Sp := Submodule.span ℝ (({e, f} : Finset Sp) : Set Sp)
  have hK : finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card ({e, f} : Finset Sp)).trans Finset.card_le_two
  have hne : K ≠ ⊤ := by
    intro h
    rw [h, finrank_top, finrank_euclideanSpace_fin] at hK
    omega
  have hbot : Kᗮ ≠ ⊥ := fun h => hne (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have h1 : ⟪e, n⟫ = 0 :=
    (Submodule.mem_orthogonal K n).1 hn e (Submodule.subset_span (by simp))
  have h2 : ⟪f, n⟫ = 0 :=
    (Submodule.mem_orthogonal K n).1 hn f (Submodule.subset_span (by simp))
  exact ⟨n, hn0, by rw [real_inner_comm]; exact h1, by rw [real_inner_comm]; exact h2⟩

private lemma dep_of_finrank {v w : Sp} (hv : v ≠ 0)
    (h : finrank ℝ (Submodule.span ℝ ({v, w} : Set Sp)) ≤ 1) : ∃ c : ℝ, w = c • v := by
  have hle : Submodule.span ℝ ({v} : Set Sp) ≤ Submodule.span ℝ ({v, w} : Set Sp) :=
    Submodule.span_mono (by simp)
  have h1 : finrank ℝ (Submodule.span ℝ ({v} : Set Sp)) = 1 := finrank_span_singleton hv
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [h1]; exact h)
  have hw : w ∈ Submodule.span ℝ ({v} : Set Sp) := by
    rw [heq]
    exact Submodule.subset_span (by simp)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
  exact ⟨c, hc.symm⟩

/-! ### Edges -/

/-- The zone step: an edge and a face that is a segment exposed by a normal
orthogonal to the edge have the same edge vector up to sign. -/
private lemma edge_zone (S : Finset Sp)
    (hs : ∀ f : Sp, f ≠ 0 → CS (expF (convexHull ℝ (S : Set Sp)) f))
    {a b f₀ : Sp} (hab : a ≠ b) (hf₀ : f₀ ≠ 0) (ha : a ∈ maxPts S f₀) (hb : b ∈ maxPts S f₀)
    (hseg₀ : ∀ x ∈ maxPts S f₀, x ∈ segment ℝ b a)
    {p q f₁ : Sp} (hf₁ : f₁ ≠ 0) (hperp : ⟪f₁, a - b⟫ = 0) (hp : p ∈ maxPts S f₁)
    (hq : q ∈ maxPts S f₁) (hseg₁ : ∀ x ∈ maxPts S f₁, x ∈ segment ℝ p q) :
    q - p = a - b ∨ p - q = a - b := by
  have hF₀ : expF (convexHull ℝ (S : Set Sp)) f₀ = segment ℝ b a := expF_eq_segment hb ha hseg₀
  have hF₁ : expF (convexHull ℝ (S : Set Sp)) f₁ = segment ℝ p q := expF_eq_segment hp hq hseg₁
  have hperp₀ : ⟪f₀, a - b⟫ = 0 := by
    rw [inner_sub_right, maxPts_inner_eq ha hb, sub_self]
  suffices hsuff : ∃ d : Sp, ⟪d, a - b⟫ = 0 ∧
      diffSet (expF (segment ℝ p q) d) = diffSet (segment ℝ b a) by
    obtain ⟨d, hd, hdiff⟩ := hsuff
    exact seg_match hab hd hdiff
  by_cases hline : ∀ t : ℝ, f₀ + t • (f₁ - f₀) ≠ 0
  · refine ⟨f₁ - f₀, by rw [inner_sub_left, hperp, hperp₀, sub_zero], ?_⟩
    have hz := zone S hs f₀ (f₁ - f₀) hline 1
    have h1 : f₀ + (1 : ℝ) • (f₁ - f₀) = f₁ := by module
    have hd : ⟪f₁ - f₀, a - b⟫ = 0 := by rw [inner_sub_left, hperp, hperp₀, sub_zero]
    rw [h1, hF₁, hF₀, expF_of_const (seg_const hd)] at hz
    exact hz
  · obtain ⟨t, ht⟩ := not_forall.1 hline
    have ht := not_not.1 ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at ht
      exact hf₀ ht
    have hc : f₁ = ((t - 1) / t) • f₀ := by
      have h1 : t • f₁ = (t - 1) • f₀ := by
        have h2 : t • f₁ - (t - 1) • f₀ = f₀ + t • (f₁ - f₀) := by module
        rw [← sub_eq_zero, h2, ht]
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rcases lt_trichotomy ((t - 1) / t) 0 with hneg | hzero | hpos
    · obtain ⟨n, hn0, hne, hnf⟩ := exists_orthogonal (a - b) f₀
      have hnn : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn0
      have hnf₁ : ⟪n, f₁⟫ = 0 := by rw [hc, real_inner_smul_right, hnf, mul_zero]
      have hline₁ : ∀ r : ℝ, f₀ + r • (n - f₀) ≠ 0 := by
        intro r hr
        have h1 : ⟪n, f₀ + r • (n - f₀)⟫ = 0 := by rw [hr, inner_zero_right]
        simp only [inner_add_right, real_inner_smul_right, inner_sub_right, hnf] at h1
        have hr0 : r = 0 := by
          rcases mul_eq_zero.1 (by linarith : r * ⟪n, n⟫ = 0) with h2 | h2
          · exact h2
          · exact absurd h2 hnn.ne'
        rw [hr0, zero_smul, add_zero] at hr
        exact hf₀ hr
      have hline₂ : ∀ r : ℝ, n + r • (f₁ - n) ≠ 0 := by
        intro r hr
        have h1 : ⟪n, n + r • (f₁ - n)⟫ = 0 := by rw [hr, inner_zero_right]
        simp only [inner_add_right, real_inner_smul_right, inner_sub_right, hnf₁] at h1
        have hr1 : r = 1 := by
          rcases mul_eq_zero.1 (by linarith : (1 - r) * ⟪n, n⟫ = 0) with h2 | h2
          · linarith
          · exact absurd h2 hnn.ne'
        rw [hr1] at hr
        have h2 : n + (1 : ℝ) • (f₁ - n) = f₁ := by module
        rw [h2] at hr
        exact hf₁ hr
      have hz₁ := zone S hs f₀ (n - f₀) hline₁ 1
      have hz₂ := zone S hs n (f₁ - n) hline₂ 1
      have e₁ : f₀ + (1 : ℝ) • (n - f₀) = n := by module
      have e₂ : n + (1 : ℝ) • (f₁ - n) = f₁ := by module
      have hd₁ : ⟪n - f₀, a - b⟫ = 0 := by rw [inner_sub_left, hne, hperp₀, sub_zero]
      have hd₂ : ⟪f₁ - n, a - b⟫ = 0 := by rw [inner_sub_left, hperp, hne, sub_zero]
      rw [e₁, hF₀, expF_of_const (seg_const hd₁)] at hz₁
      rw [e₂, hF₁] at hz₂
      refine ⟨f₁ - n, hd₂, ?_⟩
      rw [hz₂, ← hz₁]
      have hcn : ∀ x ∈ expF (convexHull ℝ (S : Set Sp)) n,
          ∀ y ∈ expF (convexHull ℝ (S : Set Sp)) n, ⟪n, x⟫ = ⟪n, y⟫ :=
        fun x hx y hy => expF_inner_eq hx hy
      have hcn' : ∀ x ∈ expF (convexHull ℝ (S : Set Sp)) n,
          ∀ y ∈ expF (convexHull ℝ (S : Set Sp)) n, ⟪-n, x⟫ = ⟪-n, y⟫ := by
        intro x hx y hy
        simp only [inner_neg_left, hcn x hx y hy]
      have r₁ : n - f₀ = n + (-f₀) := by module
      have r₂ : f₁ - n = -n + (-((t - 1) / t)) • (-f₀) := by
        rw [hc]
        module
      rw [r₁, r₂, expF_add_const hcn, expF_add_const hcn', expF_smul_pos (neg_pos.2 hneg)]
    · exfalso
      rw [hzero, zero_smul] at hc
      exact hf₁ hc
    · refine ⟨0, inner_zero_left _, ?_⟩
      have hsame : expF (convexHull ℝ (S : Set Sp)) f₁ = expF (convexHull ℝ (S : Set Sp)) f₀ := by
        rw [hc, expF_smul_pos hpos]
      rw [hF₁, hF₀] at hsame
      have hc0 : ∀ x ∈ segment ℝ p q, ∀ y ∈ segment ℝ p q, ⟪(0 : Sp), x⟫ = ⟪(0 : Sp), y⟫ := by
        intro x _ y _
        simp
      rw [expF_of_const hc0, hsame]

/-- An edge of the hull of the finite set, with its endpoints in order. -/
private def IsEdge (S : Finset Sp) (a b : Sp) : Prop :=
  a ≠ b ∧ ∃ f : Sp, f ≠ 0 ∧ a ∈ maxPts S f ∧ b ∈ maxPts S f ∧
    ∀ x ∈ maxPts S f, x ∈ segment ℝ b a

private lemma span_neg_singleton (x : Sp) :
    Submodule.span ℝ ({-x} : Set Sp) = Submodule.span ℝ ({x} : Set Sp) := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self x)
  · rw [Submodule.span_singleton_le_iff_mem]
    have h := Submodule.neg_mem _ (Submodule.mem_span_singleton_self (R := ℝ) (-x))
    rwa [neg_neg] at h

private lemma parallel_edges (S : Finset Sp)
    (hs : ∀ f : Sp, f ≠ 0 → CS (expF (convexHull ℝ (S : Set Sp)) f))
    {a b a' b' : Sp} (h : IsEdge S a b) (h' : IsEdge S a' b')
    (hspan : Submodule.span ℝ ({a - b} : Set Sp) = Submodule.span ℝ ({a' - b'} : Set Sp)) :
    a' - b' = a - b ∨ b' - a' = a - b := by
  obtain ⟨hab, f₀, hf₀, ha, hb, hseg₀⟩ := h
  obtain ⟨-, f₁, hf₁, ha', hb', hseg₁⟩ := h'
  have hmem : a - b ∈ Submodule.span ℝ ({a' - b'} : Set Sp) := by
    rw [← hspan]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hperp : ⟪f₁, a - b⟫ = 0 := by
    rw [← hc, real_inner_smul_right, inner_sub_right, maxPts_inner_eq ha' hb', sub_self, mul_zero]
  exact edge_zone S hs hab hf₀ ha hb hseg₀ hf₁ hperp hb' ha' hseg₁

/-- One representative for each line spanned by a vector of a finite set. -/
private lemma line_representatives (D : Finset Sp) :
    ∃ (m : ℕ) (r : Fin m → Sp), (∀ i, r i ∈ D) ∧
      (∀ d ∈ D, ∃ i, Submodule.span ℝ ({r i} : Set Sp) = Submodule.span ℝ ({d} : Set Sp)) ∧
      ∀ i j, Submodule.span ℝ ({r i} : Set Sp) = Submodule.span ℝ ({r j} : Set Sp) → i = j := by
  classical
  let lines : Finset (Submodule ℝ Sp) := D.image fun d => Submodule.span ℝ ({d} : Set Sp)
  let e := lines.equivFin
  have hex : ∀ i : Fin lines.card, ∃ d ∈ D,
      Submodule.span ℝ ({d} : Set Sp) = ((e.symm i : lines) : Submodule ℝ Sp) :=
    fun i => Finset.mem_image.1 (e.symm i).2
  choose r hrD hr using hex
  refine ⟨lines.card, r, hrD, ?_, ?_⟩
  · intro d hd
    refine ⟨e ⟨Submodule.span ℝ ({d} : Set Sp), Finset.mem_image_of_mem _ hd⟩, ?_⟩
    rw [hr, Equiv.symm_apply_apply]
  · intro i j hij
    rw [hr, hr] at hij
    exact e.symm.injective (Subtype.ext hij)

/-- Collinear maximizers lie on a segment between two of them. -/
private lemma generic_segment (S : Finset Sp) (hS : S.Nonempty) (f : Sp)
    (hcol : ∀ p ∈ maxPts S f, ∀ q ∈ maxPts S f, ∀ r ∈ maxPts S f,
      finrank ℝ (Submodule.span ℝ ({q - p, r - p} : Set Sp)) ≤ 1) :
    ∃ p ∈ maxPts S f, ∃ q ∈ maxPts S f, ∀ x ∈ maxPts S f, x ∈ segment ℝ p q := by
  obtain ⟨p₂, hp₂, hmax⟩ := S.exists_max_image (fun x => ⟪f, x⟫) hS
  have hT : (maxPts S f).Nonempty := ⟨p₂, mem_maxPts.2 ⟨hp₂, hmax⟩⟩
  by_cases hall : ∃ p₀ ∈ maxPts S f, ∃ p₁ ∈ maxPts S f, p₀ ≠ p₁
  · obtain ⟨p₀, hp₀, p₁, hp₁, hne⟩ := hall
    have hv : p₁ - p₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hvv : 0 < ⟪p₁ - p₀, p₁ - p₀⟫ := real_inner_self_pos.2 hv
    have hlin : ∀ x ∈ maxPts S f, ∃ c : ℝ, x = p₀ + c • (p₁ - p₀) := by
      intro x hx
      obtain ⟨c, hc⟩ := dep_of_finrank hv (hcol p₀ hp₀ p₁ hp₁ x hx)
      exact ⟨c, by rw [← hc]; abel⟩
    obtain ⟨q, hq, hqmax⟩ := (maxPts S f).exists_max_image (fun x => ⟪p₁ - p₀, x⟫) hT
    obtain ⟨p, hp, hpmin⟩ := (maxPts S f).exists_min_image (fun x => ⟪p₁ - p₀, x⟫) hT
    refine ⟨p, hp, q, hq, fun x hx => ?_⟩
    obtain ⟨cp, rfl⟩ := hlin p hp
    obtain ⟨cq, rfl⟩ := hlin q hq
    obtain ⟨cx, rfl⟩ := hlin x hx
    have h1 := hpmin _ hx
    have h2 := hqmax _ hx
    simp only [inner_add_right, real_inner_smul_right] at h1 h2
    have hpx : cp ≤ cx := by
      have : cp * ⟪p₁ - p₀, p₁ - p₀⟫ ≤ cx * ⟪p₁ - p₀, p₁ - p₀⟫ := by linarith
      exact le_of_mul_le_mul_right this hvv
    have hxq : cx ≤ cq := by
      have : cx * ⟪p₁ - p₀, p₁ - p₀⟫ ≤ cq * ⟪p₁ - p₀, p₁ - p₀⟫ := by linarith
      exact le_of_mul_le_mul_right this hvv
    rcases eq_or_lt_of_le (hpx.trans hxq) with heq | hlt
    · have hcx : cx = cp := le_antisymm (by rw [heq]; exact hxq) hpx
      rw [hcx]
      exact left_mem_segment ℝ _ _
    · have hpos : 0 < cq - cp := sub_pos.2 hlt
      refine ⟨(cq - cx) / (cq - cp), (cx - cp) / (cq - cp),
        div_nonneg (sub_nonneg.2 hxq) hpos.le, div_nonneg (sub_nonneg.2 hpx) hpos.le, ?_, ?_⟩
      · field_simp
        ring
      · have hsum : (cq - cx) / (cq - cp) + (cx - cp) / (cq - cp) = 1 := by
          field_simp
          ring
        have hmix : (cq - cx) / (cq - cp) * cp + (cx - cp) / (cq - cp) * cq = cx := by
          field_simp
          ring
        calc (((cq - cx) / (cq - cp)) • (p₀ + cp • (p₁ - p₀)) +
              ((cx - cp) / (cq - cp)) • (p₀ + cq • (p₁ - p₀)))
            = ((cq - cx) / (cq - cp) + (cx - cp) / (cq - cp)) • p₀ +
              ((cq - cx) / (cq - cp) * cp + (cx - cp) / (cq - cp) * cq) • (p₁ - p₀) := by
                module
          _ = p₀ + cx • (p₁ - p₀) := by rw [hsum, hmix, one_smul]
  · obtain ⟨p₀, hp₀⟩ := hT
    refine ⟨p₀, hp₀, p₀, hp₀, fun x hx => ?_⟩
    have hxp : x = p₀ := by
      by_contra hne
      exact hall ⟨x, hx, p₀, hp₀, hne⟩
    rw [hxp]
    exact left_mem_segment ℝ _ _

/-- The width statement for a face that is a segment. -/
private lemma fw_of_segment {S : Finset Sp} {m : ℕ} {u : Fin m → Sp} {f p q : Sp}
    (hpS : p ∈ S) (hqS : q ∈ S)
    (hF : expF (convexHull ℝ (S : Set Sp)) f = segment ℝ p q) (g : Sp)
    (hsum : (∑ i, if ⟪f, u i⟫ = 0 then |⟪g, u i⟫| else 0) = (1 / 2) * |⟪g, q - p⟫|) :
    ∃ a b : Sp, a ∈ S ∧ a ∈ expF (convexHull ℝ (S : Set Sp)) f ∧
      b ∈ expF (convexHull ℝ (S : Set Sp)) f ∧
      (∀ x ∈ expF (convexHull ℝ (S : Set Sp)) f, ⟪g, b⟫ ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ ⟪g, a⟫) ∧
      ⟪g, a⟫ - ⟪g, b⟫ = 2 * ∑ i, if ⟪f, u i⟫ = 0 then |⟪g, u i⟫| else 0 := by
  rw [hF, hsum]
  have hgq : ⟪g, q - p⟫ = ⟪g, q⟫ - ⟪g, p⟫ := inner_sub_right _ _ _
  by_cases h : 0 ≤ ⟪g, q - p⟫
  · refine ⟨q, p, hqS, right_mem_segment ℝ p q, left_mem_segment ℝ p q, fun x hx => ?_, ?_⟩
    · obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg hx
      simp only [inner_add_right, real_inner_smul_right]
      constructor
      · nlinarith
      · nlinarith
    · rw [abs_of_nonneg h, hgq]
      ring
  · have h := not_le.1 h
    refine ⟨p, q, hpS, left_mem_segment ℝ p q, right_mem_segment ℝ p q, fun x hx => ?_, ?_⟩
    · obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg hx
      simp only [inner_add_right, real_inner_smul_right]
      constructor
      · nlinarith
      · nlinarith
    · rw [abs_of_neg h, hgq]
      ring

/-! ### Exceptional normals and the main argument -/

/-- The line of normals of the plane through three points, when it is a line. -/
private noncomputable def planeNormal (p q r : Sp) : Submodule ℝ Sp :=
  if finrank ℝ ((Submodule.span ℝ ({q - p, r - p} : Set Sp))ᗮ : Submodule ℝ Sp) ≤ 1 then
    (Submodule.span ℝ ({q - p, r - p} : Set Sp))ᗮ else ⊥

private lemma planeNormal_finrank (p q r : Sp) : finrank ℝ (planeNormal p q r) ≤ 1 := by
  unfold planeNormal
  by_cases h : finrank ℝ ((Submodule.span ℝ ({q - p, r - p} : Set Sp))ᗮ : Submodule ℝ Sp) ≤ 1
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    simp

private lemma collinear_of_not_mem {f p q r : Sp} (hf : f ∉ planeNormal p q r)
    (hq : ⟪f, q - p⟫ = 0) (hr : ⟪f, r - p⟫ = 0) :
    finrank ℝ (Submodule.span ℝ ({q - p, r - p} : Set Sp)) ≤ 1 := by
  by_contra hgt
  have hsum :=
    Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({q - p, r - p} : Set Sp))
  rw [finrank_euclideanSpace_fin] at hsum
  have hle : finrank ℝ ((Submodule.span ℝ ({q - p, r - p} : Set Sp))ᗮ : Submodule ℝ Sp) ≤ 1 := by
    omega
  apply hf
  unfold planeNormal
  rw [if_pos hle, Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm f (q - p),
    real_inner_comm f (r - p), hq, hr]
  simp

private noncomputable def planeNormalT (t : Sp × Sp × Sp) : Submodule ℝ Sp :=
  planeNormal t.1 t.2.1 t.2.2

private theorem h3' : H3' := by
  classical
  intro S hi hs
  have hS : S.Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (hi.mono interior_subset))
  let D : Finset Sp :=
    ((S ×ˢ S).filter fun ab => IsEdge S ab.1 ab.2).image fun ab => ab.1 - ab.2
  have hD : ∀ d, d ∈ D ↔ ∃ a b, IsEdge S a b ∧ a - b = d := by
    intro d
    constructor
    · intro hd
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨ab.1, ab.2, (Finset.mem_filter.1 hab).2, rfl⟩
    · rintro ⟨a, b, hE, rfl⟩
      refine Finset.mem_image.2 ⟨(a, b),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hE⟩, rfl⟩
      · obtain ⟨-, f, -, ha, -, -⟩ := hE
        exact (mem_maxPts.1 ha).1
      · obtain ⟨-, f, -, -, hb, -⟩ := hE
        exact (mem_maxPts.1 hb).1
  obtain ⟨m, r, hrD, hrep, hrinj⟩ := line_representatives D
  refine ⟨m, fun i => (1 / 2 : ℝ) • r i,
    insert ⊥ ((S ×ˢ S ×ˢ S).image planeNormalT),
    Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.1 hK with rfl | hK
    · simp
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hK
      exact planeNormal_finrank _ _ _
  · intro f hf g
    have hf0 : f ≠ 0 := fun h0 =>
      hf ⊥ (Finset.mem_insert_self _ _) (by rw [h0]; exact Submodule.zero_mem _)
    have hcol : ∀ p ∈ maxPts S f, ∀ q ∈ maxPts S f, ∀ r' ∈ maxPts S f,
        finrank ℝ (Submodule.span ℝ ({q - p, r' - p} : Set Sp)) ≤ 1 := by
      intro p hp q hq r' hr'
      have hmem : (p, q, r') ∈ S ×ˢ S ×ˢ S := by
        simp only [Finset.mem_product]
        exact ⟨(mem_maxPts.1 hp).1, (mem_maxPts.1 hq).1, (mem_maxPts.1 hr').1⟩
      have hB : planeNormalT (p, q, r') ∈
          insert (⊥ : Submodule ℝ Sp) ((S ×ˢ S ×ˢ S).image planeNormalT) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem planeNormalT hmem)
      have hLf : f ∉ planeNormal p q r' := hf _ hB
      exact collinear_of_not_mem hLf
        (by rw [inner_sub_right, maxPts_inner_eq hq hp, sub_self])
        (by rw [inner_sub_right, maxPts_inner_eq hr' hp, sub_self])
    obtain ⟨p, hp, q, hq, hseg⟩ := generic_segment S hS f hcol
    have hF := expF_eq_segment hp hq hseg
    have hfpq : ⟪f, q - p⟫ = 0 := by rw [inner_sub_right, maxPts_inner_eq hq hp, sub_self]
    have hZ : ∀ i, ⟪f, (1 / 2 : ℝ) • r i⟫ = 0 → q - p = r i ∨ p - q = r i := by
      intro i hi0
      obtain ⟨a, b, hE, hab⟩ := (hD (r i)).1 (hrD i)
      obtain ⟨hne, f₀, hf₀, ha, hb, hseg₀⟩ := hE
      have hperp : ⟪f, a - b⟫ = 0 := by
        rw [hab]
        rw [real_inner_smul_right] at hi0
        linarith
      have h := edge_zone S hs hne hf₀ ha hb hseg₀ hf0 hperp hp hq hseg
      rwa [hab] at h
    have hrne : ∀ i, r i ≠ 0 := by
      intro i
      obtain ⟨a, b, hE, hab⟩ := (hD (r i)).1 (hrD i)
      rw [← hab]
      exact sub_ne_zero.2 hE.1
    have hsum : (∑ i, if ⟪f, (1 / 2 : ℝ) • r i⟫ = 0 then |⟪g, (1 / 2 : ℝ) • r i⟫| else 0) =
        (1 / 2) * |⟪g, q - p⟫| := by
      by_cases hpq : p = q
      · have hqp0 : q - p = 0 := by rw [hpq, sub_self]
        have hpq0 : p - q = 0 := by rw [hpq, sub_self]
        rw [hqp0, inner_zero_right, abs_zero, mul_zero]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        intro hi0
        rcases hZ i hi0 with h | h
        · rw [hqp0] at h
          exact hrne i h.symm
        · rw [hpq0] at h
          exact hrne i h.symm
      · have hE : IsEdge S q p := ⟨Ne.symm hpq, f, hf0, hq, hp, hseg⟩
        have hqpD : q - p ∈ D := (hD _).2 ⟨q, p, hE, rfl⟩
        obtain ⟨j, hj⟩ := hrep _ hqpD
        obtain ⟨a, b, hEj, habj⟩ := (hD (r j)).1 (hrD j)
        have hpar := parallel_edges S hs hEj hE (by rw [habj]; exact hj)
        rw [habj] at hpar
        have hfj : ⟪f, (1 / 2 : ℝ) • r j⟫ = 0 := by
          rw [real_inner_smul_right]
          rcases hpar with h | h
          · rw [← h, hfpq, mul_zero]
          · rw [← h, ← neg_sub q p, inner_neg_right, hfpq, neg_zero, mul_zero]
        have hgj : |⟪g, (1 / 2 : ℝ) • r j⟫| = (1 / 2) * |⟪g, q - p⟫| := by
          rw [real_inner_smul_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          rcases hpar with h | h
          · rw [h]
          · rw [← h, ← neg_sub q p, inner_neg_right, abs_neg]
        rw [Finset.sum_eq_single j]
        · rw [if_pos hfj, hgj]
        · intro i _ hij
          rw [if_neg]
          intro hi0
          apply hij
          apply hrinj
          rw [hj]
          rcases hZ i hi0 with h | h
          · rw [h]
          · rw [← h, ← neg_sub q p, span_neg_singleton]
        · intro h
          exact absurd (Finset.mem_univ j) h
    exact fw_of_segment (mem_maxPts.1 hp).1 (mem_maxPts.1 hq).1 hF g hsum

end OMA.ZoneStep

open OMA.ZoneStep in
theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1.H3 := h3'
