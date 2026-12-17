module
public import Proofs.MvPolynomial.MvpolyMatrixZmod
public import Proofs.Matrix.MatrixSubfieldComplex2
public import Proofs.Finset.FinsetFinsuppSum
public import Proofs.Matrix.MatrixNormCardNeZero
public import Proofs.Matrix.MatrixDetLinearMap8
public import Proofs.Matrix.MatrixAlgHomZmod

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_eq_lem_98 (g : ℕ) : Fintype.card (auxDef_8359 g) = auxDef_13695 g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, auxDef_13695]

private theorem aux_lem_1422 {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) (e : ℕ) :
    AuxNs6355 (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using alg_hom_complex_lem_23 (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem sum_prod_mem_of_finset_lem_33 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → aux_sym_765 g)
    (hF : ∀ i ∈ s, AuxNs6355 (d i) (F i)) : AuxNs6355 (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using alg_hom_complex_lem_23 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem card_prod_of_sum_lem_2 (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → aux_sym_765 g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (h_step_46198 : ∀ i, AuxNs3100 M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    AuxNs3100 M W (2 ^ (auxDef_13695 g * Fintype.card ι) * (2 ^ auxDef_13695 g * H) ^ W)
      ((E + auxDef_13695 g) * W + auxDef_13695 g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := card_sum_mem_of_finset_lem_10 hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (auxDef_8359 g) * H) ^ e i) (fun i => (E + Fintype.card (auxDef_8359 g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (h_step_46198 i).pow hM (e i)
  rw [hwe, card_eq_lem_98] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem aux_lem_12114 (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (zmodDef_301 g M) = auxDef_13584 g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [zmodDef_301, aux_sym_10374, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, auxDef_13584]
  ring_nf

theorem mvpoly_card_ne_zero_lem (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → aux_sym_765 g)
    (Y : zmodDef_301 g M → ι → aux_sym_765 g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : auxDef_13695 g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ aux_sym_7552 g M ∧ AuxNs6355 (w i) (X i))
    (hY : ∀ (Γ : AuxStruct158 g M) (i : ι), Γ.aux_decl_258 (Y Γ.zmodDef_276 i) = X i)
    (h_step_46198 : ∀ κ i, AuxNs3100 M (w i) H E (Y κ i)) (h_step_17180 : AuxNs5418 g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ auxDef_3127 g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ aux_decl_846 g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = auxDef_5889 g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = auxDef_3127 g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = auxDef_12927 g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (auxDef_13584 g M * (8 * M ^ 2)) * (3 * C * k * r) ^ auxDef_13695 g := by
    rw [hS, auxDef_5889]
    ring
  have h_step_2030 : 0 < auxDef_13584 g M := by
    unfold auxDef_13584
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have h_step_49122 : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (auxDef_13695 g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul h_step_2030 this]
  have h_step_18403 : W = r * k * (S - 1) := by rw [hW, hS, auxDef_3127]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [h_step_18403, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := finsuppSumDef w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => sum_eq_lem_459 hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => sum_le_lem_155 (fun i => (hw i).1) hi₀ hsum a
  have h_step_16576 : ∀ κ a, AuxNs3100 M W (2 ^ (auxDef_13695 g * r) * (2 ^ auxDef_13695 g * H) ^ W)
      ((E + auxDef_13695 g) * W + auxDef_13695 g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact card_prod_of_sum_lem_2 hM (Y κ) w (fun i => e a i) hH (h_step_46198 κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (h_step_16576 κ a).2.2 m
  let dec : (auxDef_8359 g → Fin (2 * T + 1)) → auxDef_8359 g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (zmodDef_301 g M × (auxDef_8359 g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if aux_sym_5547 (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have h_step_19576 : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with aux_sym_6778
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have aux_sym_1982 : (aux_sym_5547 (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, auxDef_12927, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_1982 _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel h_step_49122]
  have hrows : 2 * Fintype.card (zmodDef_301 g M × (auxDef_8359 g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (zmodDef_301 g M), aux_lem_12114 hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_eq_lem_98, hT, h_step_18403, hS']
    have h := aux_le_lem_6163 (auxDef_13695 g) r k C (auxDef_13584 g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (auxDef_13584 g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (auxDef_13584 g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ auxDef_13695 g - 1) + 1)) + 1) ^ auxDef_13695 g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := aux_sym_5167.AuxStruct51.card_ne_zero_of_matrix_lem Mat A h_step_19576 hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have h_step_43751 : Function.Injective e := aux_injective_lem_126 w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, h_step_43751.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have h_step_47145 : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => h_step_43751 h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = aux_decl_846 g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, aux_decl_846, ← hS, ← hA, mul_assoc]
  ·
    have h_step_53824 : ∀ a, ∏ i, X i ^ e a i ∈ aux_sym_7552 g M ∧ AuxNs6355 W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := sum_prod_mem_of_finset_lem_33 Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => aux_lem_1422 (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [h_step_47145]
    refine h_step_17180 W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (h_step_53824 a)))
      fun Γ G _ hG m hm => ?_
    have aux_sym_3375 : Γ.aux_decl_258 (∑ a, (c a : ℂ) • ∏ i, Y Γ.zmodDef_276 i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.aux_injective_lem_330 (hG.trans aux_sym_3375.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : AuxNs2141 m
    · have h_step_25893 : aux_sym_5547 m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have aux_sym_903 : ∀ p, |m p| ≤ (T : ℤ) := aux_le_lem_710 hadm h_step_25893
      let i : auxDef_8359 g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (aux_sym_903 p); omega⟩
      have h_step_31253 : dec i = m := funext fun p => by
        have := abs_le.1 (aux_sym_903 p)
        simp only [dec, i]
        omega
      have aux_sym_10077 : ∀ j, ∑ a, wt Γ.zmodDef_276 a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.zmodDef_276, i, j)
        simp only [mulVec, dotProduct, Mat, h_step_31253, h_step_25893, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.zmodDef_276 a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * auxDef_11426 M ^ (j : ℕ)) (aux_sym_10077 j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(h_step_16576 Γ.zmodDef_276 a).1.eq_zero_of_subfield_complex_lem hM W hadm, mul_zero]

end aux_sym_5167.aux_sym_6953.AuxNs110
