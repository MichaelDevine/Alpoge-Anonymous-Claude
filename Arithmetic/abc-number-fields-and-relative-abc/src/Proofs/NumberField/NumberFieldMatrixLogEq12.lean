import Proofs.NumberField.NumberFieldMatrixFinrank41
import Proofs.General.AuxLemmas1383
import Proofs.NumberField.NumberFieldMatrixEnnrealEq4
import Proofs.NumberField.NumberFieldMatrixPrimeEq2
import Proofs.Measure.MeasureIntegralNumberField12

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs263 AuxStruct26.Sub

namespace AuxNs1331

section Graph
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrix_eq_lem_53 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    AuxNs6798.aux_sym_38 t Λ = (Λ.aux_sym_254 t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine aux_eq_lem_16641 fun x => ?_
  rw [AuxNs6798.aux_iff_lem_50]
  simp only [aux_sym_206, iff_of_matrix_lem, aux_sym_7577, aux_sym_324]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : AuxStruct6) (q : Nat.Primes) {n : A.X q}

theorem aux_eq_zero_lem_1641 {ι : Type} [Fintype ι] (n : A.X q) : A.B.aux_sym_7820 q (⊥ : A.M.Sub ι) n = 0 := by
  rw [AuxNs4244.aux_sym_7820, AuxNs3802.aux_sym_116.AuxNs5940.aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 {ι : Type} [Fintype ι] (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) : A.B.aux_sym_7820 q (⊤ : A.M.Sub ι) n = 0 := by
  have aux_sym_10069 : (A.aux_sym_68 q).T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 := hn
  rw [AuxNs4244.aux_sym_7820, AuxNs3802.aux_sym_116.AuxNs5940.aux_eq_lem_9487, aux_sym_223.card_eq_lem_13 n.pt.2, aux_sym_10069, mul_zero]

theorem aux_eq_lem_14740 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.aux_sym_7820 q (S.aux_sym_6126 S' : A.M.Sub (ι ⊕ κ)) n = A.B.aux_sym_7820 q S n + A.B.aux_sym_7820 q S' n := by
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2377, aux_sym_223.aux_eq_lem_6471 (A.B.fld_288 q S).1 (A.B.fld_288 q S').1 n.pt.2]
  rfl

theorem eq_of_matrix_lem_861 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.aux_sym_7820 q (S.map (aux_sym_9362 A.F t)) n = A.B.aux_sym_7820 q S n := by
  rw [AuxNs4244.aux_sym_7820, AuxNs2064.AuxNs1596.eq_of_matrix_lem_133 A q h S, aux_sym_223.eq_of_matrix_lem_79 h (A.B.fld_288 q S).1 n.pt.2]
  rfl

theorem aux_eq_lem_7176 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.aux_sym_7820 q T n = A.B.aux_sym_7820 q S n := by
  classical
  have act : ∀ x : ι → A.M.W, aux_sym_47 A.M.W (aux_sym_2775 A.F e) x = fun k => x (e.symm k) :=
    eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) fun k i hi => by
      simp only [aux_sym_2775, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (aux_sym_9362 A.F (aux_sym_2775 ℤ e)) := by
    rw [aux_eq_lem_14830]
    refine aux_eq_lem_16641 fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, eq_of_matrix_lem_861 A q (aux_eq_lem_9111 e)]

theorem aux_eq_zero_lem_1568 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.aux_sym_7820 q S n = 0 := by
  have eq : S = ⊥ := aux_eq_lem_16641 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, aux_eq_zero_lem_1641]

theorem sum_eq_lem_684 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.aux_sym_7820 q (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) n = ∑ j, A.B.aux_sym_7820 q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.aux_sym_7820 q (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) n = ∑ j, A.B.aux_sym_7820 q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine aux_eq_lem_7176 A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [aux_sym_46, aux_sym_46]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (aux_eq_zero_lem_1568 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← aux_eq_lem_14740]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine aux_eq_lem_7176 A q e _ (fun x => ?_) n
    rw [aux_sym_46, aux_iff_lem_1132, aux_sym_46, Option.forall]
    rfl

theorem sum_eq_lem_389 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.aux_sym_7820 q (aux_sym_10033.aux_sym_3244 U) n = ∑ j, A.B.aux_sym_7820 q (U j) n := by
  rw [← sum_eq_lem_684 A q n ι U]
  refine aux_eq_lem_7176 A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [aux_sym_46, aux_sym_10033.aux_iff_lem_857]
  rfl

variable {A q} {k : ℕ} (E : A.B.AuxNs3693 k)

theorem sum_eq_lem_74 (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) :
    A.B.aux_sym_7820 q (AuxNs6798.lam E.z E.R) n = ∑ v, (A.aux_sym_68 q).b (E.z v) n := by
  rw [AuxNs6798.lam, sum_eq_lem_389 A q (fun i : AuxNs6798.AuxNs5479 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AuxNs2064.AuxNs3377.finset_sum_eq_lem_53 q (E.int v) hn,
    AuxNs2064.AuxNs3377.finset_sum_eq_lem_159 (E.R v) fun a => A.B.aux_sym_7820 q ((E.z v).step a) n, Finset.sum_range]

theorem aux_lem_21197 : A.B.toAuxStruct53.AuxNs457 (AuxNs6798.lam E.z E.R) := by
  rw [AuxNs6798.lam, aux_sym_10033.aux_sym_3244, ← Finset.inf_univ_eq_iInf]
  exact AuxStruct26.AuxNs457.of_finset_lem_2 _ fun i _ => ((E.fin i.1).2 _).comap _

theorem sum_le_lem_298 (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) {e : ℕ} (he : 2 * E.aux_sym_5734 ≤ e) :
    ∑ v, (A.aux_sym_68 q).b (E.z v) n - (A.B.matrixEnnrealNnrealDef_2 q (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e))
      ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))).toReal ≤ A.B.aux_sym_7820 q (E.aux_decl_973 e) n := by
  classical
  set co := AuxNs6798.co E.aux_sym_9587 E.R e
  set Λ := AuxNs6798.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ AuxNs6798.AuxNs5479 E.R) := (⊤ : A.M.Sub (Fin e)).aux_sym_6126 Λ
  set t := AuxNs6798.aux_decl_172 co
  have word : A.B.toAuxStruct53.AuxNs457 S :=
    AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top _) (aux_lem_21197 E)
  have fin : A.B.matrixEnnrealNnrealDef_2 q t S ≠ ∞ := AuxNs2064.AuxNs6017.aux_ne_lem_227 A q (A.dg.summable t S word)
  have hK : (A.aux_sym_68 q).T.AuxNs94 ((A.B.aux_sym_2528 q S) ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) := by
    rw [← AuxNs3802.aux_sym_116.AuxNs5940.of_matrix_lem_71]
    exact (A.B.fld_288 q _).1
  have law := aux_sym_223.le_of_matrix_lem_123 t (A.B.fld_288 q S).1 hK (A.B.fld_288 q (S.map (aux_sym_9362 A.F t))).1
    (AuxNs3802.aux_sym_116.AuxNs5940.le_of_matrix_lem_75 A q t S) fin n.pt.2
  rw [← AuxNs3802.aux_sym_116.AuxNs5940.of_matrix_lem_71] at law
  change A.B.aux_sym_7820 q S n ≤ A.B.aux_sym_7820 q _ n + A.B.aux_sym_7820 q (S.map (aux_sym_9362 A.F t)) n + (A.B.matrixEnnrealNnrealDef_2 q t S).toReal at law
  have aux_sym_4418 : S.map (aux_sym_9362 A.F t) = ⊤ := by
    rw [AuxNs6798.eq_of_matrix_lem_439]
    exact AuxNs6798.aux_eq_lem_809 _ _ (AuxNs6798.eq_of_det_lem_2 E.toAuxStruct29 E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (AuxNs6798.AuxNs5479 E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : aux_sym_9362 A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (aux_sym_9362 A.F co) := by
    ext (i | i) j <;> simp [aux_sym_9362, Matrix.one_apply]
  have ker : S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) ⊥ = (E.aux_decl_973 e).map (aux_sym_9362 A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [AuxNs6798.eq_of_matrix_lem_439, cast, AuxNs6798.aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one e]
    exact matrix_eq_lem_53 _ _
  rw [ker, eq_of_matrix_lem_861 A q split, aux_sym_4418, aux_eq_zero_lem_800 A q hn, add_zero] at law
  rw [aux_eq_lem_14740, aux_eq_zero_lem_800 A q hn, zero_add, sum_eq_lem_74 E hn] at law
  linarith

end AuxNs1331

open AuxNs1331 in
theorem aux_lem_10190 : AuxNs1331 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logDef_120 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.aux_sym_68 q).b (E.z v) n := fun v => by
    rw [AuxStruct6.logDef_120]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · have h_step_37551 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := AuxNs3802.AuxNs603.sum_eq_lem_127 A (E.z v) (E.int v)
      rw [h_step_37551 v] at this
      simpa using this
    have hb : ∀ v, (A.aux_sym_68 q).b (E.z v) n = 0 := fun v => by
      have := AuxNs2064.AuxNs3377.finset_sum_eq_lem_53 q (E.int v) hn
      rw [h_step_37551 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [auxDef_9464, hR, mul_zero, AuxNs3802.AuxNs603.aux_eq_zero_lem_1715, aux_eq_zero_lem_1568 A q]
    simp
  · have aux_sym_9676 := AuxNs3802.aux_lem_25956 A E (2 * E.aux_sym_5734) {q} hR (by omega)
    rw [Finset.sum_singleton] at aux_sym_9676
    have twist := sum_le_lem_298 E hn (le_refl (2 * E.aux_sym_5734))
    have aux_sym_5417 := AuxNs2064.AuxNs6256.log_le_lem_568 E.H E.aux_sym_5734 hR
    have hsq : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 := sq_nonneg _
    have aux_sym_7269 := mul_nonneg hsq aux_sym_5417
    have aux_sym_8248 := mul_le_mul_of_nonneg_left twist hL
    rw [auxDef_9464]
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
