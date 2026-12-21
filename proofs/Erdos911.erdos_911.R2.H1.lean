import OMAReductions.R_Erdos911_erdos_911_R2

-- Step Erdos911.erdos_911.R2.H1: hypothesis H1 of reduction Erdos911.erdos_911.R2
-- Credit: @zepedroc
-- H1 := ∀ (d : ℝ), 0 < d → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →     4 * d * n ≤ (G.edgeSet.ncard : ℝ) →     ∃ (V : Type) (B : SimpleGraph V), Finite V ∧ Nonempty V ∧ B.IsContained G ∧       B.IsBipartite ∧ G.edgeSet.ncard ≤ 4 * B.edgeSet.ncard ∧       ∀ v, d ≤ ((B.neighborSet v).ncard : ℝ)

open SimpleGraph Finset

/-- Large cut: some two-colouring of the vertices is proper on at least half of the edges.
Averaging over all colourings; flipping the colour of one endpoint of an edge pairs the
colourings separating that edge with those that do not. -/
private lemma e911_cut {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ f : Fin n → Bool,
      G.edgeSet.ncard ≤ 2 * (G ⊓ (⊤ : SimpleGraph Bool).comap f).edgeSet.ncard := by
  classical
  by_contra hcon
  push Not at hcon
  let E : Finset (Sym2 (Fin n)) := (Set.toFinite G.edgeSet).toFinset
  let r : (Fin n → Bool) → Sym2 (Fin n) → Prop :=
    fun f e => e ∈ ((⊤ : SimpleGraph Bool).comap f).edgeSet
  have hE : G.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card G.edgeSet
  have hX : ∀ f : Fin n → Bool,
      (G ⊓ (⊤ : SimpleGraph Bool).comap f).edgeSet.ncard = (E.filter (r f)).card := by
    intro f
    rw [← Set.ncard_coe_finset, edgeSet_inf]
    congr 1
    ext e
    simp only [Set.mem_inter_iff, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      E, r]
  have hlt : ∀ f : Fin n → Bool,
      (E.filter (r f)).card < (E.filter (fun e => ¬ r f e)).card := by
    intro f
    have h1 := hcon f
    rw [hX, hE] at h1
    have h2 := card_filter_add_card_filter_not (s := E) (r f)
    omega
  have hsum : ∑ f : Fin n → Bool, (E.filter (r f)).card
      < ∑ f : Fin n → Bool, (E.filter (fun e => ¬ r f e)).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hlt f)
  have heq : ∑ f : Fin n → Bool, (E.filter (r f)).card
      = ∑ f : Fin n → Bool, (E.filter (fun e => ¬ r f e)).card := by
    have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n → Bool))) (t := E) r
    have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n → Bool))) (t := E) (fun f e => ¬ r f e)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h1 h2
    rw [h1, h2]
    refine Finset.sum_congr rfl fun e => ?_
    induction e with
    | h u v =>
      intro he
      have hadj : G.Adj u v := by
        have := (Set.Finite.mem_toFinset _).mp he
        exact this
      have huv : u ≠ v := G.ne_of_adj hadj
      have key : ∀ f : Fin n → Bool,
          r (Function.update f u (!f u)) s(u, v) ↔ ¬ r f s(u, v) := by
        intro f
        simp only [r, mem_edgeSet, comap_adj, top_adj]
        rw [Function.update_self, Function.update_of_ne huv.symm]
        cases f u <;> cases f v <;> simp
      refine Finset.card_bij' (fun f _ => Function.update f u (!f u))
        (fun f _ => Function.update f u (!f u)) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ _, fun h => (key f).mp h hf.2⟩
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ _, (key f).mpr hf.2⟩
      · intro f _
        simp
      · intro f _
        simp
  omega

/-- Pruning: a subgraph in which every vertex is isolated or has degree at least d,
losing at most d edges per vertex. Take a subgraph maximising the number of edges plus
d times the number of isolated vertices; deleting the edges at a vertex of small positive
degree would increase this quantity. -/
private lemma e911_prune {n : ℕ} (C : SimpleGraph (Fin n)) (d : ℝ) (hd : 0 < d) :
    ∃ H : SimpleGraph (Fin n), H ≤ C ∧
      (∀ v, H.neighborSet v = ∅ ∨ d ≤ ((H.neighborSet v).ncard : ℝ)) ∧
      (C.edgeSet.ncard : ℝ) ≤ H.edgeSet.ncard + d * n := by
  classical
  let Φ : {H : SimpleGraph (Fin n) // H ≤ C} → ℝ := fun H =>
    (H.1.edgeSet.ncard : ℝ) + d * ({w | H.1.neighborSet w = ∅}.ncard : ℝ)
  have hnon : Nonempty {H : SimpleGraph (Fin n) // H ≤ C} := ⟨⟨C, le_rfl⟩⟩
  obtain ⟨⟨H, hHC⟩, hmax⟩ := Finite.exists_max Φ
  refine ⟨H, hHC, ?_, ?_⟩
  · intro v
    by_contra hcon
    push Not at hcon
    obtain ⟨hne, hlt⟩ := hcon
    have hle := hmax ⟨H.deleteIncidenceSet v, (H.deleteIncidenceSet_le v).trans hHC⟩
    simp only [Φ] at hle
    have hedge : (H.deleteIncidenceSet v).edgeSet.ncard + (H.neighborSet v).ncard
        = H.edgeSet.ncard := by
      rw [edgeSet_deleteIncidenceSet]
      have h1 : (H.incidenceSet v).ncard = (H.neighborSet v).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (H.incidenceSetEquivNeighborSet v)
      rw [← h1]
      exact Set.ncard_sdiff_add_ncard_of_subset (H.incidenceSet_subset v)
    have hz : {w | H.neighborSet w = ∅}.ncard + 1
        ≤ {w | (H.deleteIncidenceSet v).neighborSet w = ∅}.ncard := by
      apply Nat.succ_le_of_lt
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, mem_neighborSet] at hw ⊢
        intro x hx
        exact hw x (H.deleteIncidenceSet_le v hx)
      · intro hsub
        have hv : v ∈ {w | (H.deleteIncidenceSet v).neighborSet w = ∅} := by
          simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, mem_neighborSet,
            deleteIncidenceSet_adj]
          intro x hx
          exact hx.2.1 rfl
        have hv' : H.neighborSet v = ∅ := by simpa using hsub hv
        exact hne.ne_empty hv'
    have hedgeR : ((H.deleteIncidenceSet v).edgeSet.ncard : ℝ) + ((H.neighborSet v).ncard : ℝ)
        = (H.edgeSet.ncard : ℝ) := by exact_mod_cast hedge
    have hzR : ({w | H.neighborSet w = ∅}.ncard : ℝ) + 1
        ≤ ({w | (H.deleteIncidenceSet v).neighborSet w = ∅}.ncard : ℝ) := by exact_mod_cast hz
    nlinarith [mul_le_mul_of_nonneg_left hzR hd.le]
  · have hle := hmax ⟨C, le_rfl⟩
    simp only [Φ] at hle
    have hz : ({w | H.neighborSet w = ∅}.ncard : ℝ) ≤ n := by
      have h1 : {w | H.neighborSet w = ∅}.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hz0 : (0 : ℝ) ≤ ({w | C.neighborSet w = ∅}.ncard : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hz hd.le, mul_nonneg hd.le hz0]

theorem OMA.solution : OMA.R_Erdos911_erdos_911_R2.H1 := by
  intro d hd n G hn hG
  obtain ⟨f, hf⟩ := e911_cut G
  obtain ⟨H, hHC, hdeg, hH⟩ := e911_prune (G ⊓ (⊤ : SimpleGraph Bool).comap f) d hd
  have hfR : (G.edgeSet.ncard : ℝ)
      ≤ 2 * ((G ⊓ (⊤ : SimpleGraph Bool).comap f).edgeSet.ncard : ℝ) := by
    exact_mod_cast hf
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : 0 < d * n := mul_pos hd hnR
  have h4R : (G.edgeSet.ncard : ℝ) ≤ 4 * (H.edgeSet.ncard : ℝ) := by nlinarith
  have h4 : G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard := by exact_mod_cast h4R
  have hpos : 0 < H.edgeSet.ncard := by
    have h0 : (0 : ℝ) < H.edgeSet.ncard := by nlinarith
    exact_mod_cast h0
  refine ⟨↥H.support, H.induce H.support, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    induction e with
    | h u v => exact ⟨⟨u, (H.mem_support).mpr ⟨v, (H.mem_edgeSet).mp he⟩⟩⟩
  · exact (IsContained.of_le (hHC.trans inf_le_left)).trans' ⟨Copy.induce H H.support⟩
  · refine ⟨Coloring.mk (fun v => if f v.1 then (0 : Fin 2) else 1) ?_⟩
    intro v w hvw
    have h1 : H.Adj v.1 w.1 := hvw
    have h2 : f v.1 ≠ f w.1 := (hHC h1).2
    revert h2
    cases f v.1 <;> cases f w.1 <;> simp
  · have hsub : H.edgeSet ⊆ Sym2.map Subtype.val '' (H.induce H.support).edgeSet := by
      intro e he
      induction e with
      | h u v =>
        have huv : H.Adj u v := (H.mem_edgeSet).mp he
        exact ⟨s(⟨u, (H.mem_support).mpr ⟨v, huv⟩⟩, ⟨v, (H.mem_support).mpr ⟨u, huv.symm⟩⟩),
          huv, rfl⟩
    have hle : H.edgeSet.ncard ≤ (H.induce H.support).edgeSet.ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    omega
  · intro v
    obtain ⟨w, hw⟩ := (H.mem_support).mp v.2
    rcases hdeg v.1 with h0 | hge
    · exact absurd h0 (Set.Nonempty.ne_empty ⟨w, hw⟩)
    · have hsub : H.neighborSet v.1 ⊆ Subtype.val '' (H.induce H.support).neighborSet v := by
        intro x hx
        have hvx : H.Adj v.1 x := (H.mem_neighborSet v.1 x).mp hx
        exact ⟨⟨x, (H.mem_support).mpr ⟨v.1, hvx.symm⟩⟩, hvx, rfl⟩
      have hle : (H.neighborSet v.1).ncard ≤ ((H.induce H.support).neighborSet v).ncard :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
      have hleR : ((H.neighborSet v.1).ncard : ℝ)
          ≤ (((H.induce H.support).neighborSet v).ncard : ℝ) := by exact_mod_cast hle
      exact hge.trans hleR
