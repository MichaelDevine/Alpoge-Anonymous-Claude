module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial IntermediateField

namespace AuxNs2154

section AuxNs1421
variable {X s : ℕ}

theorem aux_lem_11419 (h_step_52281 : auxDef_4380) (hX : 2 ≤ X) {a c : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X a y) (hac : a ≤ c) :
    AuxNs211 X c y := (h_step_52281 s X a c y y hX).1 h hac

theorem aux_lem_22767 (h_step_52281 : auxDef_4380) (hX : 2 ≤ X) {a c : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y)
    (h' : AuxNs211 X c y') : AuxNs211 X (a + c) (y * y') := (h_step_52281 s X a c y y' hX).2.2.2.1 h h'

theorem aux_lem_4770 : AuxNs211 X 0 (1 : auxDef_9537 s) := by
  unfold AuxNs211
  intro χ r _ _
  simp

theorem aux_lem_19578 (h_step_52281 : auxDef_4380) (hX : 2 ≤ X) {a : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X a y) (n : ℕ) :
    AuxNs211 X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using aux_lem_4770
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact aux_lem_22767 h_step_52281 hX ih h

theorem card_prod_mem_of_finset_lem_4 (h_step_52281 : auxDef_4380) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → auxDef_9537 s)
    (h : ∀ i ∈ S, AuxNs211 X a (f i)) : AuxNs211 X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_lem_4770
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact aux_lem_22767 h_step_52281 hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem aux_lem_30828 {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : aux_sym_270 X a P) (hac : a ≤ c) :
    aux_sym_270 X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def auxDef_4348 (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def auxDef_8271 (b : ℕ) : ℕ := b * b + (b + 1) * auxDef_4348 b * b

def auxDef_562 (b : ℕ) : ℕ := auxDef_8271 b + b

def auxDef_10155 (b : ℕ) : ℕ := 3 * (b + 1) * auxDef_4348 b + auxDef_562 b

def auxDef_3344 (b : ℕ) : ℕ := auxDef_10155 b * auxDef_10155 b + auxDef_10155 b

theorem aux_le_lem_1999 {b : ℕ} (aux_sym_8090 : s ≤ b) :
    2 * ((b + 1) * (auxDef_562 b + 1) ^ s) ≤ (auxDef_4348 b + 1) ^ (s + 1) := by
  have hD : auxDef_562 b + 1 ≤ (b + 1) ^ 2 * (auxDef_4348 b + 1) := by
    have h : (b + 1) ^ 2 * (auxDef_4348 b + 1) = auxDef_562 b + 1 + ((b + 1) * auxDef_4348 b + b) := by
      unfold auxDef_562 auxDef_8271
      ring
    omega
  have hM : auxDef_4348 b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold auxDef_4348
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) aux_sym_8090
  calc 2 * ((b + 1) * (auxDef_562 b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (auxDef_4348 b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (auxDef_4348 b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (auxDef_4348 b + 1) ^ s := by gcongr
    _ = auxDef_4348 b * (auxDef_4348 b + 1) ^ s := by rw [hM]
    _ ≤ (auxDef_4348 b + 1) * (auxDef_4348 b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (auxDef_4348 b + 1) ^ (s + 1) := by ring

theorem aux_le_lem_6985 {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem mvpoly_option_ne_zero_of_poly_lem (h_step_52281 : auxDef_4380) (hHK : mvpolyCoeffDef_16) (h_step_30116 : polyTraceFinrankDef)
    {b : ℕ} {Θ : auxDef_9537 s} (v : Option (Fin s) → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) (hX : 2 ≤ X) (aux_sym_8090 : s ≤ b)
    (hΘ : AuxNs211 X b Θ) (aux_sym_8921 : (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b) (aux_sym_6589 : ∀ o, aux_sym_907 X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ aux_sym_270 X (auxDef_10155 b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (localizationDef_13 s) (Θ : auxDef_5737 s) := Θ.2.tower_top
  haveI : FiniteDimensional (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ := adjoin.finiteDimensional hint
  have h_step_27300 : IsIntegral (mvpolyDef_89 s) Θ := Algebra.IsIntegral.isIntegral Θ
  have h_step_51916 : (minpoly (localizationDef_13 s) (Θ : auxDef_5737 s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (localizationDef_13 s) (Θ : auxDef_5737 s)
      ((minpoly.monic h_step_27300).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic h_step_27300).natDegree_map]
      exact aux_sym_8921
  have h_step_40863 : Module.finrank (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ ≤ b := (adjoin.finrank hint).trans_le h_step_51916
  have h_step_43633 : (Θ : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ := mem_adjoin_simple_self (localizationDef_13 s) (Θ : auxDef_5737 s)
  simp only [aux_sym_907] at aux_sym_6589
  choose y z h_step_15471 h_step_43403 h_step_8828 h_step_44395 h_step_18726 hyz using aux_sym_6589
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (auxDef_4348 b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (auxDef_4348 b - a o) : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem h_step_43633 _) (prod_mem fun o _ => mul_mem (pow_mem (h_step_15471 o) _) (pow_mem (h_step_43403 o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (auxDef_4348 b + 1)),
      AuxNs211 X (auxDef_8271 b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (auxDef_4348 b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        AuxNs211 X (auxDef_4348 b * b) (y o ^ (a o : ℕ) * z o ^ (auxDef_4348 b - a o)) := by
      intro o _
      have h := aux_lem_22767 h_step_52281 hX (aux_lem_19578 h_step_52281 hX (h_step_8828 o) (a o : ℕ))
        (aux_lem_19578 h_step_52281 hX (h_step_44395 o) (auxDef_4348 b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := aux_lem_22767 h_step_52281 hX (aux_lem_19578 h_step_52281 hX hΘ (k : ℕ)) (card_prod_mem_of_finset_lem_4 h_step_52281 hX Finset.univ _ hfac)
    refine aux_lem_11419 h_step_52281 hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (auxDef_4348 b * b) ≤ (b + 1) * (auxDef_4348 b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (auxDef_4348 b * b) ≤ b * b + (b + 1) * (auxDef_4348 b * b) := Nat.add_le_add h1 h2
      _ = auxDef_8271 b := by unfold auxDef_8271; ring
  have aux_sym_6778 : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (auxDef_4348 b + 1)), ∃ P : mvpolyDef_89 s,
      algebraMap (mvpolyDef_89 s) (localizationDef_13 s) P = Algebra.trace (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ ⟨_, hwK k a⟩ ∧
        AuxNs211 X (auxDef_8271 b + b) (ringHomDef P) :=
    fun k a => (h_step_30116 X (auxDef_8271 b) b s (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ _ (hwK k a) hX h_step_40863 (hwH k a)).2.2.1
  choose P h_step_28736 h_step_31056 using aux_sym_6778
  have hPc : ∀ k a, (P k a).totalDegree ≤ auxDef_562 b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ auxDef_562 b :=
    fun k a => ⟨(hHK X (auxDef_8271 b + b) s (P k a) hX (h_step_31056 k a)).1,
      (hHK X (auxDef_8271 b + b) s (P k a) hX (h_step_31056 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (auxDef_562 b + 1))) (Option (Fin s) → Fin (auxDef_4348 b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (auxDef_562 b + 1))) =
      (b + 1) * (auxDef_562 b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (auxDef_4348 b + 1)) = (auxDef_4348 b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := aux_le_lem_1999 (s := s) aux_sym_8090
  have hpos : 0 < (b + 1) * (auxDef_562 b + 1) ^ s := by positivity
  obtain ⟨t, aux_sym_9449, h_step_31185, aux_sym_1982⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ auxDef_562 b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have h_step_38316 := aux_le_lem_6985 (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) aux_sym_1982
  rw [hcols] at h_step_38316
  have aux_sym_8993 : ∀ a, (t a).natAbs ≤ (auxDef_4348 b + 1) ^ (s + 1) * X ^ auxDef_562 b := by
    intro a
    have h := (norm_le_pi_norm t a).trans h_step_38316
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, h_step_8153⟩ : ∃ ex : (Option (Fin s) → Fin (auxDef_4348 b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [h_step_8153] at h'
    exact Fin.ext h'
  obtain ⟨P₀, h_step_13975⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [h_step_13975, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [h_step_13975, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 aux_sym_9449
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have h_step_32789 : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * auxDef_4348 b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [h_step_8153]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), auxDef_4348 b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * auxDef_4348 b := by simp
      _ ≤ (b + 1) * auxDef_4348 b := Nat.mul_le_mul_right _ (by omega)
  have h_step_38688 : P₀.totalDegree ≤ (b + 1) * auxDef_4348 b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact h_step_32789 a
  have aux_sym_2961 : mvpolyCoeffSumDef_18 P₀ ≤ ∑ a, (t a).natAbs := by
    unfold mvpolyCoeffSumDef_18
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have h_step_41736 : aux_sym_270 X (auxDef_10155 b) P₀ := by
    have h3 : 3 * (b + 1) * auxDef_4348 b = (b + 1) * auxDef_4348 b + 2 * ((b + 1) * auxDef_4348 b) := by ring
    refine ⟨h_step_38688.trans (by unfold auxDef_10155; omega), ?_⟩
    have aux_sym_8470 : auxDef_4348 b + 1 ≤ X ^ auxDef_4348 b := aux_le_lem_644 hX _
    have hcard : (auxDef_4348 b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * auxDef_4348 b) := by
      calc (auxDef_4348 b + 1) ^ (s + 1) ≤ (X ^ auxDef_4348 b) ^ (s + 1) := Nat.pow_le_pow_left aux_sym_8470 _
        _ = X ^ ((s + 1) * auxDef_4348 b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * auxDef_4348 b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc mvpolyCoeffSumDef_18 P₀ ≤ ∑ a, (t a).natAbs := aux_sym_2961
      _ ≤ ∑ _a : Option (Fin s) → Fin (auxDef_4348 b + 1), (auxDef_4348 b + 1) ^ (s + 1) * X ^ auxDef_562 b :=
          Finset.sum_le_sum fun a _ => aux_sym_8993 a
      _ = (auxDef_4348 b + 1) ^ (s + 1) * ((auxDef_4348 b + 1) ^ (s + 1) * X ^ auxDef_562 b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * auxDef_4348 b) * (X ^ ((b + 1) * auxDef_4348 b) * X ^ auxDef_562 b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * auxDef_4348 b) + auxDef_562 b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ auxDef_10155 b := Nat.pow_le_pow_right (by omega) (by unfold auxDef_10155; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯, ∀ o, ((y' o : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) : auxDef_5737 s) = y o :=
    ⟨fun o => ⟨y o, h_step_15471 o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯, ∀ o, ((z' o : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) : auxDef_5737 s) = z o :=
    ⟨fun o => ⟨z o, h_step_43403 o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, h_step_5732⟩ : ∃ θ : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯, θ = AdjoinSimple.gen (localizationDef_13 s) (Θ : auxDef_5737 s) ∧ (θ : auxDef_5737 s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', h_step_5732]
    rfl
  have h_step_26222 : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : mvpolyDef_89 s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ auxDef_562 b
    · have aux_sym_10077 := congrFun h_step_31185 (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at aux_sym_10077
      rw [← aux_sym_10077]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := sum_le_lem_76 m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have h_step_24735 : ∀ k : Fin (b + 1), Algebra.trace (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have h_step_12338 : ∀ a, θ ^ (k : ℕ) * ((t a : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o)) =
        t a • (⟨_, hwK k a⟩ : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [h_step_12338, map_sum, map_zsmul, ← h_step_28736]
    have h := congrArg (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)) (h_step_26222 k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o)) = 0 := by
    have aux_sym_8385 : Algebra.traceForm (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯
        (∑ a, (t a : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact h_step_24735 ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯
    have hz : ∀ n, Algebra.traceForm (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯
        (∑ a, (t a : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o)) n = 0 :=
      fun n => by rw [aux_sym_8385]; rfl
    exact hnd.1 _ hz
  have h_step_27208 : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have h_step_36377 : ∀ o, z' o ≠ 0 := by
    intro o h
    apply h_step_18726 o
    have h' : ((z' o : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) : auxDef_5737 s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ auxDef_4348 b =
      ∑ a, (t a : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (auxDef_4348 b - a o) := by
    rw [h_step_13975, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [h_step_8153, ← h_step_27208 o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have aux_sym_8200 : ∏ o, z' o ^ auxDef_4348 b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h_step_36377 o)
  exact ⟨P₀, hP₀, h_step_41736, (mul_eq_zero.1 (hrel.trans hE)).resolve_right aux_sym_8200⟩

end AuxNs1421

end AuxNs2154

open AuxNs2154 in
theorem aux_lem_12324 : auxDef_9566 := by
  intro h_step_52281 _ hHK h_step_30116 aux_sym_8794
  refine ⟨auxDef_3344, fun G _ hG X b s Θ 𝒟 v j hX aux_sym_8090 hΘ aux_sym_8921 aux_sym_6589 h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, h_step_22719⟩ := mvpoly_option_ne_zero_of_poly_lem h_step_52281 hHK h_step_30116 v hX aux_sym_8090 hΘ aux_sym_8921 aux_sym_6589
  obtain ⟨P, hPs, h_step_31703, hn, hj⟩ := mvpoly_aeval_ne_zero_of_derivation_lem_2 aux_sym_8794 𝒟.D v j h1 h2 hX P₀ hP₀ hs h_step_22719
  exact ⟨P, aux_lem_30828 hX hPs (hG b), h_step_31703, hn, hj⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
