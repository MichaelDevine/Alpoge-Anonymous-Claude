module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville

def combinatoricsGraphDef_552 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem combinatorics_graph_eq_lem_2298 (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n n' : CombinatoricsGraphNs16} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem combinatorics_graph_eq_zero_lem_340 (m : CombinatoricsGraphNs16) : Nat.unpair (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem combinatorics_graph_eq_lem_5874 {n : CombinatoricsGraphNs16} (h : (Nat.unpair n.2).1 = 0) : CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem combinatorics_graph_eq_zero_lem_284 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 (combinatoricsGraphDef_552 g ω) = g (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) := by
  funext m
  apply Fin.ext
  show ((combinatoricsGraphDef_552 g ω (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m).2).1 = 0 := by rw [combinatorics_graph_eq_zero_lem_340]
  unfold combinatoricsGraphDef_552
  rw [if_pos h0]
  exact combinatorics_graph_eq_lem_2298 _ (by rw [combinatorics_graph_eq_zero_lem_340]; rfl)

theorem combinatorics_graph_eq_lem_2068 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n : CombinatoricsGraphNs16} (h : (Nat.unpair n.2).1 ≠ 0) :
    combinatoricsGraphDef_552 g ω n = ω n := by
  unfold combinatoricsGraphDef_552
  rw [if_neg h]

theorem combinatorics_graph_eq_lem_5670 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n : CombinatoricsGraphNs16} (h : (Nat.unpair n.2).1 = 0) :
    (combinatoricsGraphDef_552 g ω n : ℕ) = (g (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 (combinatoricsGraphDef_552 g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [combinatorics_graph_eq_zero_lem_284]
  rw [← this]
  exact combinatorics_graph_eq_lem_2298 _ (combinatorics_graph_eq_lem_5874 h).symm

theorem combinatorics_graph_eq_lem_1514 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (hg : g (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) = CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) :
    combinatoricsGraphDef_552 g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [combinatorics_graph_eq_lem_5670 g ω h, hg]
    exact combinatorics_graph_eq_lem_2298 _ (combinatorics_graph_eq_lem_5874 h)
  · exact combinatorics_graph_eq_lem_2068 g ω h

theorem combinatorics_graph_eq_lem_5348 (g g' : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    combinatoricsGraphDef_552 g (combinatoricsGraphDef_552 g' ω) = combinatoricsGraphDef_552 (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [combinatorics_graph_eq_lem_5670 _ _ h, combinatorics_graph_eq_lem_5670 _ _ h, combinatorics_graph_eq_zero_lem_284]
    rfl
  · rw [combinatorics_graph_eq_lem_2068 _ _ h, combinatorics_graph_eq_lem_2068 _ _ h, combinatorics_graph_eq_lem_2068 _ _ h]

theorem combinatorics_graph_iff_lem_384 {J : Finset CombinatoricsGraphNs16} {a b : ConvexMeasureStruct2 CombinatoricsGraphNs16} : (IsTensorLiouvilleLtPred J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem combinatorics_graph_iff_lem_488 {J : Finset CombinatoricsGraphNs16} {a b : ConvexMeasureStruct2 CombinatoricsGraphNs16} : (coreArithmeticDef_826 J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem combinatorics_graph_eq_lem_5696 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : combinatoricsGraphDef_552 g⁻¹ (combinatoricsGraphDef_552 g ω) = ω := by
  rw [combinatorics_graph_eq_lem_5348]
  apply combinatorics_graph_eq_lem_1514
  rw [inv_mul_cancel]
  rfl

theorem combinatorics_graph_eq_lem_422 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : combinatoricsGraphDef_552 g (combinatoricsGraphDef_552 g⁻¹ ω) = ω := by
  rw [combinatorics_graph_eq_lem_5348]
  apply combinatorics_graph_eq_lem_1514
  rw [mul_inv_cancel]
  rfl

def artinGaloisDef_382 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16) :=
  ⟨combinatoricsGraphDef_552 g, combinatoricsGraphDef_552 g⁻¹, combinatorics_graph_eq_lem_5696 g, combinatorics_graph_eq_lem_422 g⟩

theorem combinatorics_graph_eq_lem_4788 : artinGaloisDef_382 1 = 1 := by
  ext ω n
  exact congrArg (fun x : ConvexMeasureStruct2 CombinatoricsGraphNs16 => (x n : ℕ)) (combinatorics_graph_eq_lem_1514 1 ω rfl)

theorem combinatorics_graph_eq_zero_lem_396 (g g' : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) : artinGaloisDef_382 (g * g') = artinGaloisDef_382 g * artinGaloisDef_382 g' := by
  ext ω n
  show (combinatoricsGraphDef_552 (g * g') ω n : ℕ) = (combinatoricsGraphDef_552 g (combinatoricsGraphDef_552 g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [combinatorics_graph_eq_lem_5670 _ _ h, combinatorics_graph_eq_lem_5670 _ _ h, combinatorics_graph_eq_zero_lem_284]
    rfl
  · rw [combinatorics_graph_eq_lem_2068 _ _ h, combinatorics_graph_eq_lem_2068 _ _ h, combinatorics_graph_eq_lem_2068 _ _ h]

theorem combinatorics_graph_prop_lem_524 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g I) :
    Renaming (artinGaloisDef_382 g) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) := by
  refine ⟨fun ω => combinatorics_graph_iff_lem_384.2 fun n hn => ?_, fun ω ω' hω => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  · show combinatoricsGraphDef_552 g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, combinatorics_graph_eq_lem_5874 h⟩)
      apply Fin.ext
      rw [combinatorics_graph_eq_lem_5670 g ω h, combinatorics_graph_iff_lem_384.1 (hg.1 (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω)) _ hm]
      exact combinatorics_graph_eq_lem_2298 _ (combinatorics_graph_eq_lem_5874 h)
    · exact combinatorics_graph_eq_lem_2068 g ω h
  · show combinatoricsGraphDef_552 g ω n = combinatoricsGraphDef_552 g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m).2).1 = 0 := by rw [combinatorics_graph_eq_zero_lem_340]
    have hres : (coreArithmeticDef_826 I) (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω') :=
      combinatorics_graph_iff_lem_488.2 fun m' hm' => combinatorics_graph_iff_lem_488.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := combinatorics_graph_iff_lem_488.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [combinatorics_graph_eq_lem_5670 g ω h0, combinatorics_graph_eq_lem_5670 g ω' h0]
    have hmm : ((CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m).1, (Nat.unpair (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m).2).2) = m := by rw [combinatorics_graph_eq_zero_lem_340]; rfl
    rw [combinatorics_graph_eq_lem_2298 _ hmm, combinatorics_graph_eq_lem_2298 _ hmm, hgm m hm]

theorem combinatorics_graph_eq_lem_3816 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : ConvexMeasureNs1526 (artinGaloisDef_382 g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, combinatorics_graph_prop_lem_524 hI⟩

def IsCoreArithmeticEqPred10 : SchemesCurvesNs400 CombinatoricsGraphNs16 →* SchemesCurvesNs400 CombinatoricsGraphNs16 where
  toFun g := ⟨artinGaloisDef_382 g.1, combinatorics_graph_eq_lem_3816 g⟩
  map_one' := Subtype.ext combinatorics_graph_eq_lem_4788
  map_mul' g g' := Subtype.ext (combinatorics_graph_eq_zero_lem_396 g.1 g'.1)

theorem combinatorics_graph_eq_lem_4638 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (m : CombinatoricsGraphNs16) :
    ((IsCoreArithmeticEqPred10 g).1 ω (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m) : ℕ) = (g.1 (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) m : ℕ) := by
  have := congrArg (fun x : ConvexMeasureStruct2 CombinatoricsGraphNs16 => (x m : ℕ)) (combinatorics_graph_eq_zero_lem_284 g.1 ω)
  exact this

theorem combinatorics_graph_eq_lem_876 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n : CombinatoricsGraphNs16} (hn : ∀ m, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m ≠ n) :
    (IsCoreArithmeticEqPred10 g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (combinatorics_graph_eq_lem_5874 h)
  exact combinatorics_graph_eq_lem_2068 g.1 ω h

theorem combinatorics_graph_eq_lem_3944 {I : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : Renaming g.1 I) (σ : Equiv.Perm CombinatoricsGraphNs16) (s : SchemesCurvesNs400 CombinatoricsGraphNs16)
    (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n) :
    s * g * s⁻¹ = IsCoreArithmeticEqPred10 g := by
  have hsi : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (combinatoricsGraphDef_552 g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, combinatorics_graph_eq_zero_lem_340]
    have h_step_hyp_23306 : (coreArithmeticDef_826 I) (s.1⁻¹ ω) (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) := combinatorics_graph_iff_lem_488.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := combinatorics_graph_iff_lem_488.1 (hg.2 _ _ h_step_hyp_23306) _ hI
    rw [hg', combinatorics_graph_eq_lem_5670 g.1 ω h0]
    exact combinatorics_graph_eq_lem_2298 _ (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 (hn.trans (combinatorics_graph_eq_lem_5874 h0).symm)).2
  ·
    rw [combinatorics_graph_iff_lem_384.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, combinatorics_graph_eq_lem_5874 h0])
        rw [this]; exact hm
      rw [combinatorics_graph_eq_lem_5670 g.1 ω h0, combinatorics_graph_iff_lem_384.1 (hg.1 (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω)) _ hm]
      exact combinatorics_graph_eq_lem_2298 _ (combinatorics_graph_eq_lem_5874 h0).symm
    · rw [combinatorics_graph_eq_lem_2068 g.1 ω h0]

def CoreArithmeticNs2236 (I : Finset CombinatoricsGraphNs16) : Prop := ∀ n ∈ I, ∀ m, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 m ≠ n

end ArtinDedekindLSeries.ArtinGaloisNs748
