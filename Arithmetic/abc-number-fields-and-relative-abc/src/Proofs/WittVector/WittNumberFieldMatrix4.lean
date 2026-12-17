import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs3647

theorem lin_indep_of_matrix_det_lem {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have aux_sym_6589 : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM aux_sym_6589) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def auxDef_13215 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then aux_sym_198 w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem sum_lem_48 (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    aux_sym_198 u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * aux_sym_198 u α (k β) := by
  simp only [aux_sym_198, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring

theorem aux_lem_26369 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, aux_sym_198 w α (k β) = 0) (i : ι) :
    aux_sym_7624 (shift k i) (Sum.elim w w') fun α => auxDef_13215 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, aux_sym_198 (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [sum_lem_48]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [aux_sym_198, Fintype.sum_sum_type, auxDef_13215]
    · rw [sum_lem_48]
      simp [aux_sym_198, Fintype.sum_sum_type, Fintype.sum_prod_type, auxDef_13215, mul_comm]

theorem of_matrix_det_lem_32 {A : AuxStruct6} (P : A.aux_sym_7730) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜 → A.AuxStruct4) (k : σ' → 𝒜 → ℤ) (hw : AuxNs6901 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => aux_sym_198 w' β (k β')).det)) :
    AuxNs6901 P (auxDef_13215 (ι := ι) w w' k) := by
  set f : A.AuxStruct4 →+* aux_sym_1256.aux_sym_7932 P.1 := WittVector.constantCoeff.comp P.2 with hf
  have aux_sym_6395 : (Matrix.of fun β β' => f (aux_sym_198 w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => aux_sym_198 w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => aux_sym_198 w' β (k β')) =
        Matrix.of fun β β' => f (aux_sym_198 w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine lin_indep_of_matrix_det_lem (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw aux_sym_6395
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [auxDef_13215]
  · simp only [Matrix.of_apply, auxDef_13215, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def nnrealDef_122 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def nnrealDef_231 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem nnreal_sum_le_lem_7 {A : AuxStruct6} (S : AuxNs218 A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : nnrealSumDef_8) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    aux_sym_1573 S (∑ i : Fin N, nnrealDef_122 a i) (nnrealDef_231 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.fld_2906))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, nnrealDef_122 a i) (.inl α, j) : ℝ) -
      nnrealDef_231 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, nnrealDef_122, nnrealDef_231]
  have h2 : ∀ i β j, |((∑ i' : Fin N, nnrealDef_122 a i') (.inr (i, β), j) : ℝ) -
      nnrealDef_231 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, nnrealDef_122, nnrealDef_231]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem aux_lem_12453 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    aux_sym_7624 (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (auxDef_13215 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [aux_sym_198, Fintype.sum_sum_type, auxDef_13215]⟩

theorem of_nnreal_lem_112 (aux_sym_9749 : aux_sym_5167.E.zmodDef_97) {A : AuxStruct6} {n : ℕ} {S : AuxNs218 A n} {P : A.aux_sym_7730}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.AuxNs4076 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.AuxNs4076 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (aux_sym_9749 _ _ _ _ _ hE hp)).trans he⟩

theorem aux_sym_10951 {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hL : L.AuxNs220) :
    100 ≤ L.ε ∧ L.S.aux_sym_9945 ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.aux_sym_5341 ≤ L.μ₁ := by
  obtain ⟨⟨hU, aux_sym_1930, h_step_25206⟩, ⟨aux_sym_6910, -, h_step_29808⟩, -, h_step_3340, ⟨h_step_15434, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have aux_sym_4540 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have aux_sym_7338 : (0 : ℝ) < L.U := by linarith
  have aux_sym_6170 : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast h_step_25206
  have aux_sym_5328 : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans aux_sym_6910
  have aux_sym_4637 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos aux_sym_7338 5]
  have aux_sym_9461 : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.aux_sym_8186.nonneg
  have h_step_22897 : (1 : ℝ) ≤ L.S.aux_sym_4644 := by exact_mod_cast L.S.one_le
  have aux_sym_542 := pow_pos aux_sym_7338 5
  have aux_sym_8256 := pow_pos aux_sym_7338 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_1884.ε, le_div_iff₀ aux_sym_542]
    linarith
  · have aux_sym_6613 : L.S.aux_sym_9945 * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.aux_sym_9945 ≤ 2 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) := by
        rw [AuxNs218.aux_sym_9945]
        have : (L.S.aux_sym_4644 : ℝ) ^ 2 ≤ (L.S.aux_sym_4644 : ℝ) ^ 3 := pow_le_pow_right₀ h_step_22897 (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h_step_20279 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans aux_sym_5328
      have aux_sym_7858 : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have aux_sym_755 : 0 ≤ L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3 := by positivity
      have aux_sym_6595 : 0 ≤ L.S.aux_sym_9945 := by rw [AuxNs218.aux_sym_9945]; positivity
      calc L.S.aux_sym_9945 * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 aux_sym_8256.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right aux_sym_7858 aux_sym_9461
    rw [aux_sym_1884.h, le_div_iff₀ aux_sym_8256]
    exact aux_sym_6613
  · rw [aux_sym_1884.top, aux_sym_1884.h]
    field_simp
  · rw [aux_sym_1884.h]
    positivity
  · rw [aux_sym_1884.ε]
    field_simp
  · nlinarith
  · have aux_sym_7054 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have aux_sym_7522 := pow_pos aux_sym_7338 14
    have aux_sym_2033 := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right aux_sym_7054 aux_sym_2033).trans hJ2
    rcases le_or_gt L.S.aux_sym_5341 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos aux_sym_7522.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.aux_sym_5341) ≤ (L.U : ℝ) ^ 15 * L.S.aux_sym_5341 := by
        rw [e]
        nlinarith [mul_pos aux_sym_7522 h]
      nlinarith

theorem exp_le_lem_44 {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hL : L.AuxNs220) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, h_step_26212, hN, -⟩, -⟩ := hL
  have aux_sym_4540 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have aux_sym_10678 : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have aux_sym_7054 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have aux_sym_542 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_54759 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.aux_sym_8911 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.aux_sym_8911 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h_step_26212])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem exp_card_exists_lem {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hL : L.AuxNs220) (h_step_25942 : AuxNs6484)
    (aux_sym_8997 : aux_sym_5167.E.auxDef_14071) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) (V : Fin N × σ' → auxDef_263)
    (h_step_36678 : AuxNs6477 (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have h_step_44737 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, aux_sym_8997 _ _ _ hg fun l v => v (.inl l)⟩)
    ((h_step_25942 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_step_36678).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v aux_sym_6589 α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := aux_sym_6589 _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have aux_sym_7858 : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, aux_sym_7858]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right h_step_44737 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem of_matrix_det_lem_62 (h_step_39162 : AuxNs2398) (h_step_21929 : nnrealDef_185) {A : AuxStruct6} {n : ℕ} {S : AuxNs218 A n}
    {P : A.aux_sym_7730} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → auxDef_263} (aux_sym_5944 : ∀ l, aux_sym_1256.Loc (Z l))
    (V : Fin N × σ' → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜 → A.AuxStruct4) (k : σ' → 𝒜 → ℤ)
    (aux_sym_5181 : ∀ α β, aux_sym_198 w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : aux_sym_4202) (hrep : S.AuxNs4076 P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => aux_sym_198 w' β (k β')).det))
    (hoff : aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (shift k i) (Sum.elim Z V)) p') :
    S.AuxNs4076 P (Sum.elim Z V) (auxDef_13215 w w' k) (nnrealDef_122 a i) (g • y) e (p - p') := by
  classical
  have hfr : AuxNs6901 P (auxDef_13215 (ι := Fin N) w w' k) := of_matrix_det_lem_32 P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (h_step_21929 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' aux_sym_5944 hoff (aux_lem_26369 w w' k aux_sym_5181 i)
  have hs := ((h_step_39162 S P (auxDef_13215 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (nnrealDef_122 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [nnrealDef_122]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [nnrealDef_122, this]

theorem nnreal_of_sum_lem (h_step_39162 : AuxNs2398) (aux_sym_9749 : aux_sym_5167.E.zmodDef_97) {A : AuxStruct6} {n : ℕ}
    {S : AuxNs218 A n} {P : A.aux_sym_7730} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜 → A.AuxStruct4) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.AuxNs4076 P Z (auxDef_13215 w w' k) (∑ i : Fin N, nnrealDef_122 a i) x e p)
    (hgd : aux_sym_1573 S (∑ i : Fin N, nnrealDef_122 a i) (nnrealDef_231 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.AuxNs4076 P Z (auxDef_13215 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have h_step_42058 := aux_sym_9749 _ _ _ _ _ hE hp
  have aux_sym_8186 := h_step_39162 S P (auxDef_13215 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.aux_sym_283 (auxDef_13215 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.aux_sym_283 (auxDef_13215 w w' k) (nnrealDef_231 (N : ℝ≥0) a) P E :=
    (aux_sym_8186.sub (τ := σ) Sum.inl (nnrealDef_231 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [nnrealDef_231]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.auxDef_6224 P x) (S.aux_sym_283 (auxDef_13215 w w' k) (nnrealDef_231 (N : ℝ≥0) a) P E)
        ≤ dist (A.auxDef_6224 P x) (S.aux_sym_283 (auxDef_13215 w w' k) (∑ i, nnrealDef_122 a i) P E) +
          dist (S.aux_sym_283 (auxDef_13215 w w' k) (∑ i, nnrealDef_122 a i) P E)
            (S.aux_sym_283 (auxDef_13215 w w' k) (nnrealDef_231 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E h_step_42058) (by rw [(aux_sym_8186.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end AuxNs3647

open AuxNs3647 in
theorem aux_lem_17908 : auxDef_2295 := by
  intro h_step_49001 h_step_28269 h_step_39162 h_step_21929 h_step_25942 h_step_5812 aux_sym_7634 A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c h_step_1921 hσ'
    aux_sym_5181 aux_sym_6395 h_step_19206 hk h_step_51950 Z aux_sym_5944
  obtain ⟨y, h_step_40135, h_step_53422⟩ := h_step_51950 Z aux_sym_5944
  obtain ⟨-, -, -, -, aux_sym_8997, -, -, h_step_38009, aux_sym_1328, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, aux_sym_9749, -, h_step_19143, -, -⟩ := aux_sym_5167.E.aux_lem_24737
  obtain ⟨hε, aux_sym_6613, htop, hh, h_step_18230, hκ, hμ⟩ := aux_sym_10951 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_6778 : L.S.aux_sym_79 ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have aux_sym_6804 : 0 < N := hN ▸ pow_pos (by have := hL.aux_sym_9825.1; omega) _
  have h_step_42370 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose mvpolyComplexFinsetDef_8 h_step_55388 using aux_sym_5944.1
  have h_step_42346 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion mvpolyComplexFinsetDef_8 : Finset aux_sym_247) : Set aux_sym_247) := fun l =>
    (h_step_55388 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem mvpolyComplexFinsetDef_8 (Finset.mem_univ l)))
  obtain ⟨V, I', h_step_336, hV⟩ := h_step_38009 (τ := Fin N × σ') (Finset.univ.biUnion mvpolyComplexFinsetDef_8) fun _ => L.x
  have h_step_36678 : AuxNs6477 (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := aux_sym_1328 Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV h_step_336 (fun _ _ _ _ => rfl) h_step_42346 aux_sym_5944
      (fun _ => le_rfl) (aux_sym_1256.aux_sym_1069.aux_eq_zero_lem_86 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → auxDef_263) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact h_step_19143 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add h_step_1921.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨h_step_44240, h_step_24217⟩ := exp_le_lem_44 hL hcard
  have aux_sym_9871 := (h_step_25942 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_step_36678).1 L.S
    (by rintro (l | m); exacts [h_step_1921.aux_sym_7269 l, le_rfl])
  choose g hoff using exp_card_exists_lem hL h_step_25942 aux_sym_8997 z k Z V h_step_36678 hσ' hk
  have hunit := (h_step_49001 L.S).unit _ (L.J ^ 2) aux_sym_6395 h_step_19206
  have h_step_52168 : L.S.AuxNs6603 (c * L.μ₁ + 2 * L.J ^ 2) fun P => AuxNs6901 P (auxDef_13215 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.AuxNs4076 P (Sum.elim Z V) (auxDef_13215 w w' k) (nnrealDef_122 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (h_step_49001 L.S).mono ((h_step_49001 L.S).and h_step_53422 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨of_matrix_det_lem_32 P w w' k hrep.1 hu, fun i => ?_⟩
    exact of_matrix_det_lem_62 h_step_39162 h_step_21929 hP aux_sym_5944.1 V w w' k aux_sym_5181 a y _ _ _ i (g i) hrep hu (hoff i)
  have h_step_11948 : ∀ i, A.AuxNs12 L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨h_step_40135.1.aux_sym_192 _, AuxNs2793.aux_lem_1490 h_step_40135.2.1 _, (A.aux_eq_lem_5493 _ h_step_40135.1).trans_le h_step_40135.2.2⟩
  have h_step_31557 : Fintype.card (Fin N) * L.ρ ≤ L.S.aux_sym_4644 := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.aux_sym_9825.1; omega)
      (by norm_num))) hL.low.1
  have aux_sym_5024 : D + c * L.h + L.S.aux_sym_9945 ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast h_step_1921.aux_sym_4293
    have aux_sym_3777 : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have h_step_43387 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := h_step_1921.ht
    rw [htop] at this ⊢
    nlinarith
  have h_step_473 : 0 ≤ L.top := by rw [htop]; positivity
  have h_step_4946 : ∑ _i : Fin N, (D + c * L.h + L.S.aux_sym_9945) ≤ L.S.aux_sym_9049 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_42370]
    have h_step_3545 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.aux_sym_9945) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left aux_sym_5024 (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right h_step_3545 h_step_473
      _ ≤ L.S.aux_sym_9049 := hL.low.2.1
  obtain ⟨x, h_step_1471, h_step_29034⟩ := h_step_5812 L.S (Sum.elim Z V) (auxDef_13215 w w' k) (nnrealDef_122 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ h_step_11948 h_step_31557 h_step_4946 h_step_52168
  have hgd : aux_sym_1573 L.S (∑ i : Fin N, nnrealDef_122 a i) (nnrealDef_231 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := nnreal_sum_le_lem_7 L.S h_step_28269 N a L.U (by exact_mod_cast h_step_1921.sum)
    have h0 : 0 ≤ aux_sym_1573 L.S (∑ i : Fin N, nnrealDef_122 a i) (nnrealDef_231 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [h_step_42370, mul_div_assoc', h_step_18230]
        ring
      rw [e, h_step_42370]
      have aux_sym_3454 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have aux_sym_4540 : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ aux_sym_3454, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast aux_sym_6804)
      (show 0 < L.ε / 5 by linarith)]
  have h_step_47938 : L.S.AuxNs5071 (Sum.elim Z V) (auxDef_13215 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.aux_sym_79 + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.aux_sym_5341) := by
    refine (h_step_49001 L.S).mono h_step_29034 (by simp) fun P hP hrep => ?_
    have h := nnreal_of_sum_lem h_step_39162 aux_sym_9749 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [h_step_24217, hL.aux_sym_10912.1])
    refine of_nnreal_lem_112 aux_sym_9749 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.aux_sym_9945) := h_step_1471.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have h_step_53409 : L.S.AuxStruct302 (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := aux_sym_9871 P hP
    exact ⟨E, aux_sym_9749 _ _ _ _ _ hE h_step_44240⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := h_step_1921.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', h_step_7094, h_step_22310⟩ := aux_sym_7634 L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (auxDef_13215 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.aux_sym_79 + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.aux_sym_5341) (by exact_mod_cast aux_sym_6804) h_step_1471.1 hD h_step_47938 h_step_53409 h_step_36678.1
    ((aux_sym_1256.aux_sym_1069.aux_eq_zero_lem_86 fun ω ⟨α, h⟩ => h rfl).le.trans hL.aux_sym_10912.1.le)
    (aux_lem_12453 w w' k) h_step_1921.card hsum
  have h_step_1806 : c * L.ε + L.S.aux_sym_79 + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.aux_sym_5341 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [h_step_42370]
    push_cast
    linarith
  exact ⟨y', h_step_7094, (h_step_49001 L.S).mono h_step_22310 hm fun P _ h => of_nnreal_lem_112 aux_sym_9749 h h_step_1806 le_rfl⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
