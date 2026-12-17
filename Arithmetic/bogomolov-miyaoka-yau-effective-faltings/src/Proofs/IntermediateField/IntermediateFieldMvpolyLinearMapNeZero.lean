import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace AuxNs112

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem aux_lem_523 (b : aux_sym_3292 L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, aux_sym_2745 Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, aux_sym_2745 Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.alg_hom_le_lem _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem finsupp_sum_eq_of_finset_lem_10 (Z : Finset (aux_sym_9762 Ω F)) (g : aux_sym_9762 Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : AuxNs84 Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end AuxNs112

theorem aux_sym_10476 : auxDef_14124 := by
  intro ⟨hC, hA⟩ h_step_36575 hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q aux_sym_1323 aux_sym_1492 using fun j => (hB.aux_sym_5632 F y hy _ _ hS.aux_sym_82).aux_sym_7810 _ _ (hR j).aux_sym_82
  obtain ⟨c, a, Z, c1, rfl, aux_sym_10146, aux_sym_10046⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [aux_sym_1323])
  obtain ⟨s1, -, s2⟩ := (h_step_36575 Ω F).1 S hS
  have h1 : ∀ b : aux_sym_3292 L t, aux_sym_2135 (fun s : S => (s : F)) 1 b.1 (∑ s : S, aux_sym_2745 Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨AuxNs112.aux_lem_523 b hS.aux_sym_82 c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := aux_sym_10046 b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, aux_sym_8753⟩ := (v2 u).1 hu
    have aux_sym_10939 := aux_lem_6926 hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.aux_sym_350 ^ aux_sym_3308 Ω S P)) ≤ aux_decl_367 (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.aux_sym_350 ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.aux_lem_119 hC e (by simpa using P.aux_sym_1014 hC.aux_sym_7194 u1 aux_sym_10939),
      P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 u1 aux_sym_10939, map_mul, map_mul] at hP
    have h0 := (hL.size _ (of_finset_lem_265 hS) P).aux_sym_233 b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' aux_sym_8753).trans u4) _)
  have h2 : ∀ j, aux_decl_262 Ω y B (aux_decl_224 K (R j)) (aux_decl_224 K S) = -∑ P ∈ Z, aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (R j)) P b) := fun j => by
    have := (aux_sym_1492 j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show aux_sym_6598 Ω (fun s : S => (s : F)) = aux_sym_3308 Ω S from rfl, aux_sym_10146.2.2, AuxNs112.finsupp_sum_eq_of_finset_lem_10] at this
    simp only [aux_sym_6081, h1, aux_sym_1385, aux_sym_8397 hA ht, zero_mul, add_zero, aux_decl_372, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, aux_sym_10146, fun α => ?_⟩
  have h3 : ∀ P, (aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, aux_sym_6166 T → aux_sym_6166 T' → (aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (T * T')) P b)) =
        (aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K T) P b)) + aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K T') P b) := fun T T' h h' => by
      have z := hL.size _ (of_finset_lem_265 h) P
      have z' := hL.size _ (of_finset_lem_265 h') P
      rw [(hL.add _ _ _ (of_finset_lem_265 h) (of_finset_lem_265 h') fun V _ => by rw [eq_of_finset_lem_273 h h', aux_lem_32305]).2,
        ← hm.fld_1035.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => aux_lem_10854 (z.aux_sym_233 b).ne' (z'.aux_sym_233 b).ne')
    have one : (aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 finset_lem_62 finset_lem_62
    have pow : ∀ T : Finset F, aux_sym_6166 T → ∀ n : ℕ, (aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (T ^ n)) P b)) =
        n * aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (aux_sym_6166.aux_decl_100 _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, aux_decl_262, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, aux_decl_262, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end aux_sym_5167.AuxNs6225.AuxNs4727
