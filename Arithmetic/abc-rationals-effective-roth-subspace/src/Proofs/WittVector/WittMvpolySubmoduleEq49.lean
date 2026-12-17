import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq13
import Proofs.WittVector.WittMvpolyRingHom36
import Proofs.WittVector.WittMvpolySubmoduleMem21
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyIdeal3

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem aux_eq_lem_8657 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsupp_eq_lem_61 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem finsupp_eq_lem_128 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (aux_sym_9444.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [aux_sym_9444.finsupp_eq_lem_29, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem finsupp_le_lem_9 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section aux_sym_2528
variable (p : ℕ) (hn : 0 < n)

private abbrev auxDef_12336 : (auxDef_6520 ι φ s →₀ ℕ) →+ aux_sym_87 (fun _ : auxDef_6520 ι φ s => n) :=
  aux_sym_9444.up (aux_sym_9444.aux_decl_417 (dep := fun _ : auxDef_6520 ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem aux_lem_25201 (K : Type) [Field K] (l : auxDef_6520 ι φ s) :
    aux_sym_2528 p (fun _ : auxDef_6520 ι φ s => n) K (X l) =
      X (aux_sym_9444.aux_decl_417 (dep := fun _ : auxDef_6520 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [aux_sym_2528, aeval_X]
  simp only [aux_sym_3790, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem sum_mem_of_finset_lem_60 (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → auxDef_6520 ι φ s →₀ ℕ) (c : α → ℤ) :
    aux_sym_2528 p (fun _ : auxDef_6520 ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (auxDef_12336 p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => aux_sym_9444.eq_of_mvpoly_alg_hom_lem_2 (aux_lem_25201 p hn K) _ _

private theorem coeff_finsupp_mem_of_mvpoly_lem_2 (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → auxDef_6520 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem finsupp_lem_27 (τ : ι → ℝ) (a : ι →₀ ℕ) :
    auxDef_3497 p n k τ (auxDef_12336 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (aux_sym_5226 n k τ) a := by
  rw [auxDef_3497, finsupp_eq_lem_128, aux_eq_lem_8657, ← finsupp_eq_lem_61]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [aux_sym_9444.aux_decl_417, pow_zero, mul_one]
  rfl

end aux_sym_2528

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem finsupp_lem_54 (N : ℕ) (m : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) (c : K) :
    coeffFinsuppSumDef p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (auxDef_10509 n hn) (N - auxDef_3497 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [coeffFinsuppSumDef, hc]
  · simp [coeffFinsuppSumDef, support_monomial, hc]

private theorem sum_eq_of_finset_lem_49 (N : ℕ) {α : Type} (S : Finset α)
    (F : α → AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :
    coeffFinsuppSumDef p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, coeffFinsuppSumDef p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (aux_lem_17306 (hn := hn) (τ := τ) N)) F S

private theorem aux_lem_23690 {B : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)} {E : ℕ}
    (hB : B ∈ submoduleDef_45 p _ K (aux_sym_7156 n k τ) E) (m : ℕ) :
    coeffFinsuppSumDef p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      coeffFinsuppSumDef p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, aux_eq_lem_13152, pow_zero]
  | succ m ih =>
    have aux_sym_6184 := (aux_iff_lem_1394 _ _).1
      (by simpa only [← Nat.cast_mul] using aux_mem_lem_1507 hB m)
    rw [pow_succ, pow_succ, ← ih, ← aux_lem_890 aux_sym_6184 ((aux_iff_lem_1394 _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem of_mvpoly_lem_447 (U : MvPolynomial ι ℤ) :
    coeffFinsuppSumDef p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * aux_sym_10427 (aux_sym_5226 n k τ) U)
        (aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → auxDef_6520 ι φ s) U))) =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (aux_sym_45 (s := s) (φ := φ)
        (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) U) U)) := by
  rw [coeff_finsupp_mem_of_mvpoly_lem_2, aux_sym_45, sum_mem_of_finset_lem_60 p hn, sum_mem_of_finset_lem_60 p hn, sum_eq_of_finset_lem_49]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finsupp_lem_54, finsupp_lem_27, map_add, aux_sym_9444.finsupp_eq_lem_29,
    ← mul_tsub]
  rfl

include hn in
private theorem mem_of_mvpoly_lem_119 (U : MvPolynomial ι ℤ) :
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → auxDef_6520 ι φ s) U)) ∈
      auxDef_8765 p (aux_sym_1256.aux_sym_7932 p) n k τ (p ^ (n - 1) * aux_sym_10427 (aux_sym_5226 n k τ) U) := by
  rw [coeff_finsupp_mem_of_mvpoly_lem_2, sum_mem_of_finset_lem_60 p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change auxDef_3497 p n k τ _ ≤ _
  rw [finsupp_lem_27]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem mem_of_mvpoly_lem_48 {d : ℕ} (V : MvPolynomial (auxDef_6520 ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) V) ∈
      submoduleDef_45 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 d := by
  have h := sum_mem_of_finset_lem_60 p hn (aux_sym_1256.aux_sym_7932 p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change aux_sym_377 p 1 _ ≤ (d : ℝ)
  rw [aux_sym_9444.finsupp_lem_33 (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem aux_le_lem_9320 {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ auxDef_1843 n k ∧ G * k + 2 * G + n * k ≤ auxDef_1843 n k := by
  have hE : auxDef_1843 n k = 12 * (c * k ^ 3) := by rw [auxDef_1843, auxDef_4315, hc]; ring
  have aux_sym_969 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have aux_sym_9068 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have aux_sym_514 : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ aux_sym_9068
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (aux_sym_969.trans aux_sym_9068)
  have aux_sym_7858 : k ^ 2 ≤ c * k ^ 3 := aux_sym_514.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have aux_sym_755 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have aux_sym_6595 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem submodule_mem_of_mvpoly_prime_lem (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}
    (hA : A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k) :
    aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ (mvpolyDef_299 p n u g j f * A) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_7156 n k τ) (auxDef_1843 n k) ∧
      auxDef_6793 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_1843 n k)
          (aux_sym_9237 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ (mvpolyDef_299 p n u g j f * A)) ∈
        (Submodule.span _ {mvpolyDef_111 (s := s) p n g j f} ⊔
            aux_sym_5167.aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ
                u)) *
          submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_1843 n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, aux_sym_5226 n k τ l ≤ c := fun l => by
    rw [aux_sym_5226, Nat.ceil_le, hc, auxDef_4315]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := aux_sym_5226 n k τ
  set U := aux_sym_10427 w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          finsupp_le_lem_9 (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsupp_eq_lem_61 c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_step_20709, h_step_11531⟩ := aux_le_lem_9320 hk hnk hg hc hU
  have hGU : G * U ≤ auxDef_1843 n k := by omega
  have h_step_4910 : A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine AuxNs2845.aux_mem_lem_966 (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (aux_sym_6919.2 fun a ha => ?_)
    rw [AuxNs2845.aux_eq_lem_14080]
    exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_step_2831⟩ := aux_mem_lem_1149 (s := s) (φ := φ) k τ hn hA h_step_4910
  set Φ := aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ A
  set B := aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → auxDef_6520 ι φ s) (u j f)))
  have hφ : aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ (mvpolyDef_299 p n u g j f * A) =
      B ^ G * Φ := by
    simp only [mvpolyDef_299, map_mul, map_pow, mvpoly_lem_31, B, Φ, G]
  have h_step_32377 := mem_of_mvpoly_lem_119 (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (aux_iff_lem_1394 _ _).2 h_step_32377
  have h_step_26362 : (G : ℝ) * U + c * k + n * k ≤ auxDef_1843 n k := by exact_mod_cast h_step_20709
  have aux_sym_6142 : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 (aux_mem_lem_1507 hB G) hφA)
    linarith
  have hΦ : Φ ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_7156 n k τ)
      ((auxDef_1843 n k - G * U : ℕ) : ℝ) := by
    refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have h_step_27561 : B ^ G ∈ auxDef_8765 p (aux_sym_1256.aux_sym_7932 p) n k τ (p ^ (n - 1) * (G * U)) :=
    (aux_iff_lem_1394 _ _).1 (by simpa only [← Nat.cast_mul] using aux_mem_lem_1507 hB G)
  have hsplit := aux_lem_890 (hn := hn) h_step_27561 ((aux_iff_lem_1394 _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, auxDef_6793, hsplit, aux_lem_23690 hn τ hB, of_mvpoly_lem_447 p hn τ]
  have aux_sym_2075 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := aux_mem_lem_1869 (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (auxDef_1843 n k - G * U)) h_step_2831
  rw [aux_sym_2075] at hH
  have hY := aux_mem_lem_1869 (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (mem_of_mvpoly_lem_48 p hn (rename (Sum.inl : ι → auxDef_6520 ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [aux_sym_2075, of_mvpoly_lem_447 p hn τ] at hY
  have hX : ∀ l : auxDef_6520 ι φ s, aux_sym_2528 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) (X l) ∈
      submoduleDef_45 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 := fun l => by
    simpa using mem_of_mvpoly_lem_48 p hn (X l) (totalDegree_X l).le
  have hrel := coeff_mem_of_mvpoly_prime_lem (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [mvpoly_coeff_of_prime_lem hn τ ρ u p] at hrel
  have h_step_40165 : mvpolyDef_103 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      aux_sym_45 (s := s) (φ := φ) w U (u j f) -
        X (auxDef_11943 ⟨j, hj⟩ f 0) * X (auxDef_11943 ⟨j, hj⟩ f 1) := rfl
  rw [h_step_40165] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have h_step_12597 : mvpolyDef_111 (s := s) p n g j f =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (auxDef_11943 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [mvpolyDef_111, auxDef_7279, hj, ↓reduceDIte, map_X, G]
  rw [h_step_12597]
  generalize aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _)
    (aux_sym_45 (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize coeffFinsuppSumDef p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * (auxDef_1843 n k - G * U))
    Φ = H at hH ⊢
  have aux_sym_6589 := hX (auxDef_11943 ⟨j, hj⟩ f 0)
  have he := hX (auxDef_11943 ⟨j, hj⟩ f 1)
  generalize aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (auxDef_11943 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at aux_sym_6589 hrel ⊢
  generalize aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (auxDef_11943 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have h_step_12743 : Y ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 D := AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have h_step_27608 : v * e ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 D := AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (aux_sym_3570 aux_sym_6589 he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_
      (aux_sym_3570 (aux_mem_lem_1507 h_step_12743 i) (aux_mem_lem_1507 h_step_27608 _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((auxDef_1843 n k - G * U : ℕ) : ℝ) = auxDef_1843 n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have h_step_21266 : (G : ℝ) * k + 2 * G + n * k ≤ auxDef_1843 n k := by exact_mod_cast h_step_11531
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 (aux_mem_lem_1507 he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 hQ hH)
    simp only [D]
    linarith

end aux_sym_4781.AuxNs1107
