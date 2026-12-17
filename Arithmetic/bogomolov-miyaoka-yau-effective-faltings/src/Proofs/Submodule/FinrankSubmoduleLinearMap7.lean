import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs5489

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

def submoduleFinsetDef_9 (hL : AuxNs2638) (G : Finset (aux_sym_9762 k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.aux_decl_218 0 f}
  add_mem' {a b} ha hb P hP := hL.aux_sym_3120 k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.aux_sym_1014 hL.aux_sym_7194 (P.aux_sym_1816 hL.fld_124 c) (hf P hP)

theorem submodule_le_of_finset_lem (hL : AuxNs2638) {G : Finset (aux_sym_9762 k F)} {U : Submodule k F}
    (h : U ≤ submoduleFinsetDef_9 hL G) : ∀ n : ℕ, U ^ n ≤ submoduleFinsetDef_9 hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.aux_sym_1816 hL.fld_124 (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.aux_sym_1014 hL.aux_sym_7194 (submodule_le_of_finset_lem hL h n ha P hP) (h hb P hP)

def linearMapDef_64 (hL : AuxNs2638) {G : Finset (aux_sym_9762 k F)} (M : Submodule k F) (hM : M ≤ submoduleFinsetDef_9 hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.aux_lem_530 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926
      (P.1.aux_sym_1816 hL.fld_124 c) (hM f.2 P.1 P.2),
      P.1.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926]

theorem aux_lem_14696 (hL : AuxNs2638) (P : aux_sym_9762 k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.aux_decl_218 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.aux_decl_218 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (1 : k)
    · simpa using P.aux_sym_1816 hL.fld_124 (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 h3 h2, h1]
    exact ⟨rfl, by simpa using P.aux_sym_1014 hL.aux_sym_7194 h3 h2⟩

theorem aux_lem_21943 (hL : AuxNs2638) (X : Frame k F) {P : aux_sym_9762 k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.aux_decl_218 0 f := by
  have h := (hL.aux_sym_3971 k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def finsetFinsuppSumDef_3 (S : Finset (aux_sym_9762 k F)) : AuxNs84 k F := ∑ P ∈ S, Finsupp.single P 1

omit [AuxNs699 k F] in
open Classical in
theorem eq_of_finset_lem_191 (S : Finset (aux_sym_9762 k F)) (P : aux_sym_9762 k F) :
    finsetFinsuppSumDef_3 S P = if P ∈ S then 1 else 0 := by
  unfold finsetFinsuppSumDef_3
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem card_eq_of_finset_lem_5 (S : Finset (aux_sym_9762 k F)) : (finsetFinsuppSumDef_3 S).aux_sym_377 = S.card := by
  classical
  unfold finsetFinsuppSumDef_3
  induction S using Finset.induction_on with
  | empty => simp [AuxNs84.aux_sym_377]
  | insert a s ha ih =>
    have h1 : AuxNs84.aux_sym_377 (Finsupp.single a (1 : ℤ) : AuxNs84 k F) = 1 := by
      unfold AuxNs84.aux_sym_377
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, AuxNs84.aux_lem_25787, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem iff_of_finset_lem_19 (hL : AuxNs2638) (X : Frame k F) {S : Finset (aux_sym_9762 k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = aux_sym_2217 k ((2 : ℤ) • X.K + 0) from rfl, hL.aux_sym_3971 k F]
    simp
  rw [hR, hL.aux_sym_3971 k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    eq_of_finset_lem_191]
  constructor
  · intro h
    refine ⟨fun P => P.aux_lem_27824 ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926
      rw [map_zero, sub_zero]
      exact P.aux_lem_27824 (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.aux_sym_1310 hL.aux_sym_7926 (P.aux_lem_27824 (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.aux_lem_27824 (by norm_num) h1
    · simpa [hP] using h P

theorem finrank_card_eq_of_finset_lem (hL : AuxNs2638) (X : Frame k F) (S : Finset (aux_sym_9762 k F))
    (hS : S.card + 2 < 2 * aux_sym_2928 k F) :
    (finrank k (aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 S)) : ℤ) = 3 * aux_sym_2928 k F - 3 - S.card := by
  have aux_sym_8921 : ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 S).aux_sym_377 = 2 * (2 * aux_sym_2928 k F - 2) - S.card := by
    rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_9692, hL.fld_1093 k F X, card_eq_of_finset_lem_5]
  rw [hL.fld_1690 k F _ (by rw [aux_sym_8921]; omega), aux_sym_8921]
  ring

open Classical in
theorem finrank_submodule_eq_zero_of_finset_lem (hL : AuxNs2638) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * aux_sym_2928 k F ≤ finrank k U + c + 3)
    (B G : Finset (aux_sym_9762 k F)) (h_step_27561 : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * aux_sym_2928 k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have h_step_41356 : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 ∅) := by
    simp [Frame.R, finsetFinsuppSumDef_3]
  have : FiniteDimensional k (X.R 2 0) := hL.fld_1753 k F _
  have : FiniteDimensional k (aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 B)) := hL.fld_1753 k F _
  have : FiniteDimensional k (aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 (B ∪ G))) := hL.fld_1753 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have h_step_32759 : aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 B) ≤ X.R 2 0 :=
    fun f hf => ((iff_of_finset_lem_19 hL X h_step_41356 f).mp hf).1
  have h_step_23223 : U ⊓ aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 B) ≤ submoduleFinsetDef_9 hL G :=
    fun f hf P hP => aux_lem_21943 hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := linearMapDef_64 hL _ h_step_23223
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have aux_sym_5181 : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 (B ∪ G)) := by
      intro v
      have hv1 := (iff_of_finset_lem_19 hL X h_step_41356 v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (iff_of_finset_lem_19 hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with h_step_55255 | hPG
      · exact hv1.2 P h_step_55255
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) aux_sym_5181
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have aux_sym_7858 := Submodule.finrank_sup_add_finrank_inf_eq U (aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 B))
    have aux_sym_755 : finrank k ↥(U ⊔ aux_sym_2217 k ((2 : ℤ) • X.K - finsetFinsuppSumDef_3 B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU h_step_32759)
    have aux_sym_1305 := finrank_card_eq_of_finset_lem hL X ∅ (by simp; omega)
    have f1 := finrank_card_eq_of_finset_lem hL X B (by omega)
    have f2 := finrank_card_eq_of_finset_lem hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint h_step_27561]; omega)
    rw [← hR] at aux_sym_1305
    rw [Finset.card_union_of_disjoint h_step_27561] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at aux_sym_1305
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((iff_of_finset_lem_19 hL X h_step_41356 v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem finset_card_eq_lem_22 {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end aux_sym_5167.AuxNs6291.Pair.AuxNs5489
