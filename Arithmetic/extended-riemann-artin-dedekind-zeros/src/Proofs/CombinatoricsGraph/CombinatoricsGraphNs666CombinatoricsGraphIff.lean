module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsCombinatoricsGraphStruct16Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticNs170Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CombinatoricsGraphNs666

open PlacedTensorLiouville

universe u

section CoreArithmeticNs2822

theorem combinatorics_graph_iff_lem_488 {I : Finset CombinatoricsGraphNs16} {a b : ConvexMeasureStruct2 CombinatoricsGraphNs16} : coreArithmeticDef_826 I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold coreArithmeticDef_826
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem combinatorics_graph_iff_lem_384 {I : Finset CombinatoricsGraphNs16} {a b : ConvexMeasureStruct2 CombinatoricsGraphNs16} : IsTensorLiouvilleLtPred I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold IsTensorLiouvilleLtPred
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm CombinatoricsGraphNs16} {s : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)}

theorem combinatorics_graph_eq_lem_5796 (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s ω (σ n) : ℕ) = ω n) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem core_arithmetic_eq_lem_46 (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s ω (σ n) : ℕ) = ω n) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (m : CombinatoricsGraphNs16) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_1748 (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem combinatorics_graph_eq_lem_904 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I)
    (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n) :
    x.IsSumEqPred 0 = x.move s := by
  have h_step_hyp_23306 : ∀ ω : ConvexMeasureStruct2 CombinatoricsGraphNs16, coreArithmeticDef_826 I (s.symm ω) (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) := fun ω =>
    combinatorics_graph_iff_lem_488.2 fun n hn => Fin.ext ((combinatorics_graph_eq_lem_5796 hs ω n).trans (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_1748 ω (hσ n hn)))
  have hoff : ∀ ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16,
      IsTensorLiouvilleLtPred I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0), ω m = ω' m := by
    intro ω ω'
    rw [combinatorics_graph_iff_lem_384]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [combinatorics_graph_eq_lem_5796 hs, combinatorics_graph_eq_lem_5796 hs] at e
      exact Fin.ext ((CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_1748 ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_1748 ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0) := by
        intro hm
        obtain ⟨k, hk, polynomial_rings_eq_lem_5740⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at polynomial_rings_eq_lem_5740
        obtain rfl := σ.injective polynomial_rings_eq_lem_5740
        exact hn hk
      exact Fin.ext ((combinatorics_graph_eq_lem_5796 hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (combinatorics_graph_eq_lem_5796 hs ω' n).symm))
  have h_step_hyp_19802 : ∀ ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16, (IsTensorLiouvilleLtPred I (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω) (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 0 ω') ∧ CombinatoricsGraphNs16.IsConvexMeasureNePred 0 ω ω') ↔
      ∀ m ∉ I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0), ω m = ω' m := by
    intro ω ω'
    rw [combinatorics_graph_iff_lem_384]
    unfold CombinatoricsGraphNs16.IsConvexMeasureNePred
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, polynomial_rings_eq_lem_5740⟩ := Finset.mem_image.1 hm
        rw [(CombinatoricsGraphNs16.matrix_linear_iff_lem_848 polynomial_rings_eq_lem_5740).2] at hk
        exact hk
      · obtain ⟨k, -, polynomial_rings_eq_lem_5740⟩ := Finset.mem_image.1 hm
        exact m.2 k polynomial_rings_eq_lem_5740
  funext t
  by_cases ht : t ≤ 0
  · have hY : ConvexMeasureNs106.ArtinGaloisNs2186 (x.core_arithmetic_eq_lem_110 I t) I := by
      show coreArithmeticDef_826 I ≤ x t ⊔ coreArithmeticDef_826 I
      exact le_sup_right
    simp only [ConvexMeasureNs406.IsSumEqPred, ConvexMeasureNs406.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : ConvexMeasureNs106 CombinatoricsGraphNs16, ConvexMeasureNs106.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← CombinatoricsGraphSwapNs.convex_measure_iff_lem_140 hY (h_step_hyp_23306 ω) (h_step_hyp_23306 ω'), hoff, and_assoc, h_step_hyp_19802]
  · have hY : ConvexMeasureNs106.ArtinGaloisNs2186 (x t) I := hx.pos t (not_le.1 ht)
    simp only [ConvexMeasureNs406.IsSumEqPred, ConvexMeasureNs406.move, if_neg ht]
    rw [show ∀ Y : ConvexMeasureNs106 CombinatoricsGraphNs16, ConvexMeasureNs106.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (CombinatoricsGraphSwapNs.convex_measure_iff_lem_140 hY (h_step_hyp_23306 ω) (h_step_hyp_23306 ω')).symm

theorem combinatorics_graph_prop_lem_112 {I S₀ S₁ : Finset CombinatoricsGraphNs16} {σ' : Equiv.Perm CombinatoricsGraphNs16} {s' : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)}
    (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (h_eq_hyp_2056 : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have zmodDef_48 : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (combinatorics_graph_eq_lem_5796 hs (s' ω) n).trans (core_arithmetic_eq_lem_46 hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [h_eq_hyp_2056 n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => combinatorics_graph_iff_lem_384.2 fun n hn => Fin.ext ((zmodDef_48 ω n).trans (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_1748 ω (hπ n hn))),
    fun ω ω' h => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  have matrix_eq_zero_lem_168 : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((zmodDef_48 ω n).trans ((congrArg Fin.val (combinatorics_graph_iff_lem_488.1 h _ matrix_eq_zero_lem_168)).trans (zmodDef_48 ω' n).symm))

theorem combinatorics_graph_prop_lem_1588 {I' : Finset CombinatoricsGraphNs16} {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)}
    (hs : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have zmodDef_48 : ∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    combinatorics_graph_eq_lem_5796 hs (g (s ω)) n
  refine ⟨fun ω => combinatorics_graph_iff_lem_384.2 fun n hn => Fin.ext ?_, fun ω ω' h => combinatorics_graph_iff_lem_488.2 fun n hn => Fin.ext ?_⟩
  · have h_step_hyp_12912 : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [zmodDef_48, combinatorics_graph_iff_lem_384.1 (hg.1 (s ω)) _ h_step_hyp_12912, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h_step_hyp_52650 : coreArithmeticDef_826 I' (s ω) (s ω') := combinatorics_graph_iff_lem_488.2 fun k hk => Fin.ext (by
      rw [core_arithmetic_eq_lem_46 hs, core_arithmetic_eq_lem_46 hs]
      exact congrArg Fin.val (combinatorics_graph_iff_lem_488.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [zmodDef_48, zmodDef_48, σ.apply_symm_apply, combinatorics_graph_iff_lem_488.1 (hg.2 _ _ h_step_hyp_52650) m hm]

end CoreArithmeticNs2822

theorem matrix_linear_eq_lem_4282 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) : CoreArithmeticNs170.ConvexMeasureNs104 𝒱 ι S := by
  induction hS with
  | gen hU => exact CoreArithmeticNs170.ConvexMeasureNs104.gen (h hU)
  | bot ι => exact CoreArithmeticNs170.ConvexMeasureNs104.bot ι
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 => exact CoreArithmeticNs170.ConvexMeasureNs104.inf h_step_hyp_39254 h_step_hyp_59888
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 => exact CoreArithmeticNs170.ConvexMeasureNs104.sup h_step_hyp_39254 h_step_hyp_59888
  | map t _ ih => exact CoreArithmeticNs170.ConvexMeasureNs104.map t ih
  | comap t _ ih => exact CoreArithmeticNs170.ConvexMeasureNs104.comap t ih

theorem combinatorics_graph_exists_lem_220 (I : Finset CombinatoricsGraphNs16) : ∃ (σ : Equiv.Perm CombinatoricsGraphNs16) (s : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : Finset CombinatoricsGraphNs16),
    (∀ (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := CombinatoricsGraphSwapNs.combinatorics_graph_exists_lem_80 I (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)
    (fun a _ b _ h => (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 h).2) (fun n _ => rfl)
  have hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ hσ, (⟨S, CombinatoricsGraphSwapNs.combinatorics_graph_mem_lem_152 hσ hS⟩ : ConvexMeasureNs1526 (CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ hσ))⟩, S,
    CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_400 hσ, hI, hS⟩

end ArtinDedekindLSeries.ArtinGaloisNs748.CombinatoricsGraphNs666
