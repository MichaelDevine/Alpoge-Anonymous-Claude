import Proofs.WittVector.WittMvpolyMatrix20
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyAlgHom5

open MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445

namespace aux_sym_5167.AuxNs2379

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem aux_eq_lem_16201 (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_377 p 1 a = aux_sym_377 p (aux_sym_5845 {0}) a + aux_sym_377 p (aux_sym_5845 {1}) a := by
  simp [sum_eq_lem_677, aux_sym_5845, Fin.sum_univ_two]

private theorem witt_eq_lem_6 (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    aux_decl_784 p K m (matrixDef_78 (WittVector p K) 0) P = P := by
  rw [aux_decl_784, show matrixDef_78 (WittVector p K) 0 = 1 from rfl, aux_sym_6310.aux_sym_324, aux_eq_lem_5603]

private def auxDef_6596 : Fin 2 → Fin 2 := ![1, 0]

private theorem aux_injective_lem_201 : Function.Injective auxDef_6596 := by decide

private theorem witt_lem_22 (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    aux_decl_784 p K m (matrixDef_78 (WittVector p K) 1) P =
      rename (AuxNs2270.aux_decl_674 (dep := auxDef_2553 2 (m + 1)) auxDef_6596 fun _ => rfl) P := by
  have huni : aux_sym_3790 p (auxDef_2553 2 (m + 1)) K = ![aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0, aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : aux_sym_6310.aux_sym_47 (matrixDef_78 (WittVector p K) 1) (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K) =
      fun k => aux_sym_3790 p (auxDef_2553 2 (m + 1)) K (auxDef_6596 k) := by
    rw [huni, witt_eq_lem_7]
    funext k; fin_cases k <;> rfl
  rw [aux_decl_784, hact, AuxNs2270.aux_lem_6972]

private theorem le_of_witt_lem_4 {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} {γ : ℝ}
    (h : aux_decl_784 p K m (matrixDef_78 (WittVector p K) 1) P ∈ submoduleDef_52 p _ K (aux_sym_5845 {0}) γ) {a : aux_sym_87 (auxDef_2553 2 (m + 1))}
    (ha : a ∈ P.support) : γ ≤ aux_sym_377 p (aux_sym_5845 {1}) a := by
  classical
  have hinj : Function.Injective (AuxNs2270.aux_decl_674 (dep := auxDef_2553 2 (m + 1)) auxDef_6596 fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : aux_sym_384 (auxDef_2553 2 (m + 1)) => x.1) hvw
    simp only [AuxNs2270.aux_decl_674, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (aux_injective_lem_201 h1.1) h1.2)
  rw [witt_lem_22] at h
  have hmem := aux_iff_lem_1923.1 h _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [AuxNs2270.aux_eq_lem_12973] at hmem
  have hω : (fun k => aux_sym_5845 {(0 : Fin 2)} (auxDef_6596 k)) = aux_sym_5845 {1} := by
    funext k; fin_cases k <;> simp [aux_sym_5845, auxDef_6596]
  rwa [hω] at hmem

private theorem eq_of_witt_matrix_lem_3 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    ev K _ (aux_sym_2671 p K m e) (aux_decl_784 p K m B' Q) = ev K _ (aux_sym_6310.aux_sym_47 B' (aux_sym_2671 p K m e)) Q := by
  rw [aux_decl_784, aux_eq_lem_16167 (ev K _ (aux_sym_2671 p K m e))]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  rw [aux_sym_3628.map, aux_sym_6310.aux_lem_148]
  exact aux_sym_6310.witt_eq_of_matrix_lem B' (fun i => witt_lem_63 (aux_sym_2671 p K m e) i) l

private theorem witt_eq_lem_15 (v : Fin 3) (e : ℕ) :
    aux_sym_3591 p K m v e = aux_sym_6310.aux_sym_47 (matrixDef_78 (WittVector p K) v) (aux_sym_2671 p K m e) := by
  have aux_sym_8526 : ∀ {ι : Type} (z : aux_sym_3628 p ι (AuxStruct4 K (auxDef_2553 3 (m + 1)))), aux_sym_3628.map (RingHom.id _) z = z :=
    fun z => funext fun l => WittVector.ext fun j => by simp [aux_sym_3628.map]
  have h := witt_eq_of_ring_hom_lem_17 (p := p) (K := K) (m := m) (RingHom.id _) v e
  rw [aux_sym_8526, aux_sym_8526] at h
  exact h

private theorem le_of_mvpoly_lem_120 {σ : Type} [DecidableEq σ] {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (h : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := h
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left, one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem aux_lem_8826 : auxDef_4016 := by
  intro hex hloc aux_sym_2511 p _ K _ _ m D i N T hT hm hi h_step_4520
  obtain ⟨P, hP0, hPN, h_step_22719⟩ := hex p K m 3 D i N T (matrixDef_78 (WittVector p K)) (by norm_num) hT hm hi h_step_4520
  refine ⟨P, hP0, hPN, fun j => aux_sym_6919.2 fun a ha => ?_, fun v e hpe => ?_⟩
  ·
    have hsum := aux_eq_lem_16201 (p := p) a
    rw [aux_iff_lem_956.1 hPN a ha] at hsum
    fin_cases j
    · have h1 := le_of_witt_lem_4 (h_step_22719 1).1 ha
      show aux_sym_377 p (aux_sym_5845 {0}) a ≤ _
      linarith
    · have h0 := aux_iff_lem_1923.1 (h_step_22719 0).1 a (by rwa [witt_eq_lem_6])
      show aux_sym_377 p (aux_sym_5845 {1}) a ≤ _
      linarith
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have h_step_206 := (h_step_22719 v).2 e he
    have h_step_47954 := hloc p K m e _ _ hpe h_step_206
    rw [eq_of_witt_matrix_lem_3] at h_step_47954
    refine aux_iff_lem_488.2 fun I b hb => ?_
    have hd := aux_sym_2511 p K m (aux_sym_288 (WittVector p K) v) (matrixDef_78 (WittVector p K) v) e _ P I
      (aux_eq_lem_12602 _ v) h_step_47954
    rw [witt_eq_lem_15] at hb
    have hle := le_of_mvpoly_lem_120 hd hb
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have aux_sym_8921 : aux_sym_377 p 1 I = ((aux_sym_8248 p I 0 : ℝ) + aux_sym_8248 p I 1) / (p : ℝ) ^ m := by
      rw [sum_eq_lem_677, Fin.sum_univ_two]
      field_simp
      simp only [auxDef_2553, Pi.one_apply, pow_succ]
      ring
    have h_step_50472 : (0 : ℝ) ≤ (aux_sym_8248 p I 0 : ℝ) + aux_sym_8248 p I 1 := by positivity
    show (_ : ℝ) ≤ _
    rw [le_div_iff₀ hq, sub_mul, aux_sym_8921, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle'
    nlinarith

end aux_sym_5167.AuxNs2379
