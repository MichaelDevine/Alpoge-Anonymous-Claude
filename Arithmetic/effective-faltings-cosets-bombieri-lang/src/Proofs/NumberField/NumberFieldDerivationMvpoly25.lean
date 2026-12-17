module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.Finset.FinsetSumProd
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.Derivation.DerivationMvpolyFinset3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs417 System
open Fintype (card)

namespace AuxNs2704

variable {S : System} (lead : S.B → S.σ)

def aux_sym_268 : S.aux_sym_311 lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def aux_sym_8476 : S.σ ⊕ S.ν → MvPolynomial (S.aux_sym_311 lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem mvpoly_eq_lem_30 (m : S.aux_sym_311 lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (aux_sym_8476 lead o) = if o = aux_sym_268 lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [aux_sym_8476, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [aux_sym_268, eq_comm, Subtype.ext_iff]
    · simp only [aux_sym_8476, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [aux_sym_268, this]
      · simp [aux_sym_268]
  · simp only [aux_sym_8476, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [aux_sym_268, eq_comm]

variable {lead}

theorem aeval_eq_lem_45 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.auxDef_3065 lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ aux_sym_268 lead) (aux_sym_8476 lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [aux_sym_8476, h, aux_sym_268]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [aux_sym_8476, h, h1]
  · simp [aux_sym_8476, aux_sym_268]

theorem aeval_eq_of_mvpoly_lem_59 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.auxDef_3065 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ aux_sym_268 lead) (aeval (aux_sym_8476 lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ aux_sym_268 lead) (aux_sym_8476 lead o)) = x from funext (aeval_eq_lem_45 hn)]

theorem mvpoly_aeval_eq_lem_107 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.auxDef_3065 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.aux_sym_311 lead ⊕ S.ν) :
    aeval (x ∘ aux_sym_268 lead) (pderiv m (aeval (aux_sym_8476 lead) P)) = aeval x (pderiv (aux_sym_268 lead m) P) := by
  have h : pderiv m (aeval (aux_sym_8476 lead) P) =
      ∑ o, aeval (aux_sym_8476 lead) (pderiv o P) * pderiv m (aux_sym_8476 lead o) := by
    convert aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_17414 _ _ (pderiv m) (aux_sym_8476 lead) P <;> congr
  rw [h]
  simp only [mvpoly_eq_lem_30, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (aux_sym_268 lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact aeval_eq_of_mvpoly_lem_59 hn _

theorem aux_eq_zero_lem_1378 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.AuxNs327 x v)
    (s : S.aux_sym_311 lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem sum_eq_lem_115 {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (aux_sym_268 lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, aux_sym_268, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem mvpoly_aeval_eq_lem_119 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.AuxNs327 x v)
    (s : S.aux_sym_311 lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (aux_sym_268 lead m) * aeval (x ∘ aux_sym_268 lead) (pderiv m (aux_sym_8476 lead o)) = v s.1 o := by
  simp only [mvpoly_eq_lem_30, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_eq_lem_115 lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [aux_eq_zero_lem_1378 hyp s ht]]
  simp

variable (lead) in
def aux_sym_3602 (i : S.ν) : MvPolynomial (S.aux_sym_311 lead ⊕ S.ν) ℤ := aeval (aux_sym_8476 lead) (S.ρ i)

theorem aux_lem_16354 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.AuxNs327 x v)
    (hn : S.auxDef_3065 lead x) :
    AuxNs332 (aux_sym_3602 lead) (x ∘ aux_sym_268 lead) fun s m => v s.1 (aux_sym_268 lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [aux_sym_3602, aeval_eq_of_mvpoly_lem_59 hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ aux_sym_268 lead) (pderiv (.inr j) (aux_sym_3602 lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, aux_sym_3602, mvpoly_aeval_eq_lem_107 hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [aux_sym_268, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [aux_sym_3602, mvpoly_aeval_eq_lem_107 hn]
    rw [sum_eq_lem_115 lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [aux_eq_zero_lem_1378 hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev aux_sym_264 : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def auxDef_6307 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : aux_sym_264 S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def aux_sym_579 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : aux_sym_264 S) : MvPolynomial (S.aux_sym_311 lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else aux_sym_8476 lead k.1 + C ((k.2.2 : ℕ) : ℤ) * aux_sym_8476 lead k.2.1

variable (lead) in
open Classical in
def aux_sym_613 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : aux_sym_264 S) : MvPolynomial (S.aux_sym_311 lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else aux_sym_8476 lead k.2.1

def auxDef_3508 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.aux_sym_311 lead)
    (k : aux_sym_264 S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem aeval_ne_zero_lem_20 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.auxDef_3065 lead x) (k : aux_sym_264 S) :
    aeval (x ∘ aux_sym_268 lead) (aux_sym_613 lead x k) ≠ 0 ∧
      aeval (x ∘ aux_sym_268 lead) (aux_sym_613 lead x k) * auxDef_6307 x k = aeval (x ∘ aux_sym_268 lead) (aux_sym_579 lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [aux_sym_613, aux_sym_579, auxDef_6307, h]
  · simp only [aux_sym_613, aux_sym_579, auxDef_6307, h, ↓reduceIte, map_add, map_mul, aeval_C, aeval_eq_lem_45 hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem mvpoly_aeval_lem_75 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.AuxNs327 x v)
    (hn : S.auxDef_3065 lead x) (s : S.aux_sym_311 lead) (k : aux_sym_264 S) :
    aeval (x ∘ aux_sym_268 lead) (aux_sym_613 lead x k) * auxDef_3508 x v s k =
      ∑ m, v s.1 (aux_sym_268 lead m) * (aeval (x ∘ aux_sym_268 lead) (pderiv m (aux_sym_579 lead x k)) -
        aeval (x ∘ aux_sym_268 lead) (pderiv m (aux_sym_613 lead x k)) * auxDef_6307 x k) := by
  by_cases h : x k.2.1 = 0
  · simp [aux_sym_613, aux_sym_579, auxDef_3508, h]
  · have hA := mvpoly_aeval_eq_lem_119 hyp s k.1
    have hB := mvpoly_aeval_eq_lem_119 hyp s k.2.1
    simp only [aux_sym_613, aux_sym_579, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, aeval_eq_lem_45 hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (aux_sym_268 lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ aux_sym_268 lead) (pderiv m (aux_sym_8476 lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have aux_sym_7858 : ∑ m, v s.1 (aux_sym_268 lead m) * (aeval (x ∘ aux_sym_268 lead) (pderiv m (aux_sym_8476 lead k.2.1)) *
        auxDef_6307 x k) = v s.1 k.2.1 * auxDef_6307 x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, aux_sym_7858]
    simp only [auxDef_3508, auxDef_6307]
    field_simp
    ring

variable (lead) in
def auxDef_11000 (k : S.Frame) (t : S.aux_sym_311 lead) : aux_sym_264 S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem aux_injective_lem_351 : Function.Injective (aux_sym_268 lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem aux_sym_6714 {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : aux_sym_388 a P) (hab : a ≤ b) :
    aux_sym_388 b P :=
  (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 ι 2 a b P 0 le_rfl).1 h hab

theorem mvpoly_lem_66 {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : aux_sym_388 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (monomial 0 c) ≤ 2 ^ 1
  rw [aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10125]
  omega

theorem mvpoly_lem_226 {ι : Type} (i : ι) : aux_sym_388 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (monomial _ 1) ≤ 2 ^ 1
  rw [aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10125]
  omega

variable (lead) in
theorem aux_lem_6979 (o : S.σ ⊕ S.ν) : aux_sym_388 1 (aux_sym_8476 lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [aux_sym_8476, dite_eq_left_of_eq_true (eq_true h)]
      exact mvpoly_lem_226 _
    · simp only [aux_sym_8476, dite_eq_right_of_eq_false (eq_false h)]
      exact mvpoly_lem_66 (c := 1) (by norm_num)
  · exact mvpoly_lem_226 _

theorem of_mvpoly_lem_13 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : AuxNs2565.aux_sym_270 β n P) (hι : card ι ≤ n) : aux_sym_388 ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_lem_311 m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem sum_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (euler : auxDef_6606) (hl : S.auxDef_12805 lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.AuxNs327 x v) (hn : S.auxDef_3065 lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, numberFieldDef_113 S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine aux_lem_3206 (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem aux_le_lem_2290 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem aux_le_lem_6682 (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem aux_le_lem_6886 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (aux_sym_5016 hG.1) 96 (G^[3] b)

theorem aux_lem_23 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (aux_le_lem_6682 n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (aux_le_lem_6886 hG n)

theorem aux_le_lem_15 {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((aux_le_lem_6682 (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (aux_sym_5016 hG.1 _))
  have h3 := (aux_le_lem_2290 hG.1 (G (n + d))).2
  have h4 := (aux_le_lem_2290 hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (aux_le_lem_6886 hG _))

end AuxNs2704

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
