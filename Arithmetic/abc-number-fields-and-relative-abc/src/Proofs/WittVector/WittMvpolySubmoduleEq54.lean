import Proofs.WittVector.WittMvpolySubmodule107
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.WittVector.WittMvpolySubmodule34

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem aux_eq_lem_8657 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsupp_eq_lem_177 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp_eq_lem_128 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (aux_sym_9444.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [aux_sym_9444.finsupp_eq_lem_29, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp_le_lem_9 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem aux_mem_lem_9 {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section aux_sym_2528
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev auxDef_4233 : (auxDef_1121 ι φ s →₀ ℕ) →+ aux_sym_87 (fun _ : auxDef_1121 ι φ s => n) :=
  aux_sym_9444.up (aux_sym_9444.aux_decl_417 (dep := fun _ : auxDef_1121 ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem aux_lem_25201 (K : Type) [Field K] (l : auxDef_1121 ι φ s) :
    aux_sym_2528 p (fun _ : auxDef_1121 ι φ s => n) K (X l) =
      X (aux_sym_9444.aux_decl_417 (dep := fun _ : auxDef_1121 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [aux_sym_2528, aeval_X]
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem aux_eq_lem_9538 (K : Type) [Field K] (b : auxDef_1121 ι φ s →₀ ℕ) (c : K) :
    aux_sym_2528 p (fun _ : auxDef_1121 ι φ s => n) K (monomial b c) = monomial (auxDef_4233 p hn b) c :=
  aux_sym_9444.eq_of_mvpoly_alg_hom_lem_2 (aux_lem_25201 p hn K) b c

private theorem sum_mem_of_finset_lem_60 (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → auxDef_1121 ι φ s →₀ ℕ)
    (c : α → ℤ) :
    aux_sym_2528 p (fun _ : auxDef_1121 ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (auxDef_4233 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, aux_eq_lem_9538]

private theorem coeff_finsupp_mem_of_mvpoly_lem_2 (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → auxDef_1121 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → auxDef_1121 ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem finsupp_lem_70 (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    aux_sym_6278 p n k τ (auxDef_4233 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (aux_sym_10288 n k τ) a := by
  rw [aux_sym_6278, finsupp_eq_lem_128, aux_eq_lem_8657, ← finsupp_eq_lem_177]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [aux_sym_9444.aux_decl_417, pow_zero, mul_one]
  rfl

end aux_sym_2528

section aux_sym_8186
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]

private theorem AuxNs5244.aux_eq_lem_12034 (hHL : AuxNs5244) {N N' : ℕ} {F G : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)}
    (hF : F ∈ submoduleDef_113 p K n k τ N) (hG : G ∈ submoduleDef_113 p K n k τ N') :
    aux_sym_10033 p K n k hn τ (N + N') (F * G) = aux_sym_10033 p K n k hn τ N F * aux_sym_10033 p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem AuxNs5244.aux_eq_lem_2343 (hHL : AuxNs5244) (N : ℕ) :
    aux_sym_10033 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (aux_decl_148 n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem AuxNs5244.aux_eq_lem_10033 (hHL : AuxNs5244) (N : ℕ) (F G : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_10033 p K n k hn τ N (F + G) = aux_sym_10033 p K n k hn τ N F + aux_sym_10033 p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem AuxNs5244.aux_mem_lem_1289 (hHL : AuxNs5244) (N : ℕ)
    {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} {d : ℝ}
    (hF : F ∈ submoduleDef_45 p _ K 1 d) : aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_45 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem AuxNs5244.aux_iff_lem_196 (hHL : AuxNs5244) (E : ℕ) (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    F ∈ submoduleDef_45 p _ K (aux_sym_2376 n k τ) E ↔ F ∈ submoduleDef_113 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem finsupp_eq_lem_3 (N : ℕ) (m : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (c : K) :
    aux_sym_10033 p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [aux_sym_10033, hc]
  · rw [aux_sym_10033, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem AuxNs5244.sum_eq_of_finset_lem_99 (hHL : AuxNs5244) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    aux_sym_10033 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, aux_sym_10033 p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [aux_sym_10033]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.aux_eq_lem_10033 hn τ, ih]

private theorem AuxNs5244.aux_eq_lem_11654 (hHL : AuxNs5244) {B : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} {E : ℕ}
    (hB : B ∈ submoduleDef_45 p _ K (aux_sym_2376 n k τ) E) (m : ℕ) :
    aux_sym_10033 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = aux_sym_10033 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.aux_eq_lem_2343 hn τ, pow_zero]
  | succ m ih =>
    have aux_sym_6184 : B ^ m ∈ submoduleDef_113 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := aux_mem_lem_1507 hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.aux_iff_lem_196 hn τ _ _).1 h
    have h_step_32377 : B ∈ submoduleDef_113 p K n k τ (p ^ (n - 1) * E) := (hHL.aux_iff_lem_196 hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.aux_eq_lem_12034 hn τ aux_sym_6184 h_step_32377]
    congr 1
    ring

end aux_sym_8186

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem AuxNs5244.of_mvpoly_lem_419 (hHL : AuxNs5244) (U : MvPolynomial ι ℤ) :
    aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * aux_sym_1547 (aux_sym_10288 n k τ) U)
        (aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → auxDef_1121 ι φ s) U))) =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) U) U)) := by
  rw [coeff_finsupp_mem_of_mvpoly_lem_2, hom, sum_mem_of_finset_lem_60 p hn, sum_mem_of_finset_lem_60 p hn, hHL.sum_eq_of_finset_lem_99 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finsupp_eq_lem_3, finsupp_lem_70, map_add, aux_sym_9444.finsupp_eq_lem_29, ← mul_tsub]
  rfl

include hn in
private theorem mem_of_mvpoly_lem_21 (U : MvPolynomial ι ℤ) :
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → auxDef_1121 ι φ s) U)) ∈
      submoduleDef_113 p (aux_sym_1256.aux_sym_7932 p) n k τ (p ^ (n - 1) * aux_sym_1547 (aux_sym_10288 n k τ) U) := by
  rw [coeff_finsupp_mem_of_mvpoly_lem_2, sum_mem_of_finset_lem_60 p hn]
  refine Submodule.sum_mem _ fun a ha => aux_mem_lem_9 ?_ _
  show aux_sym_6278 p n k τ _ ≤ _
  rw [finsupp_lem_70]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_10288 n k τ) a) ha)

include hn in
private theorem mem_of_mvpoly_lem_40 {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → auxDef_1121 ι φ s) U)) ∈
      submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 d := by
  rw [coeff_finsupp_mem_of_mvpoly_lem_2, sum_mem_of_finset_lem_60 p hn]
  refine Submodule.sum_mem _ fun a ha => aux_mem_lem_9 ?_ _
  show aux_sym_377 p 1 _ ≤ (d : ℝ)
  rw [aux_sym_9444.finsupp_lem_33 (fun _ => hn), aux_eq_lem_8657]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem aux_le_lem_9320 {n k G c0 aux_sym_1547 : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (h_step_2323 : aux_sym_1547 ≤ c0 * k) :
    G * aux_sym_1547 + c0 * k + n * k ≤ auxDef_6463 n k ∧ G * k + 2 * G + n * k ≤ auxDef_6463 n k := by
  have hE : auxDef_6463 n k = 12 * (c0 * k ^ 3) := by rw [auxDef_6463, aux_sym_6686, hc0]; ring
  have aux_sym_9068 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have aux_sym_969 : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have h_step_3248 : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * aux_sym_1547 ≤ c0 * k ^ 3 :=
    calc G * aux_sym_1547 ≤ k * (c0 * k) := Nat.mul_le_mul hG h_step_2323
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ aux_sym_9068
  have aux_sym_7858 : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := aux_sym_969
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have aux_sym_755 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have aux_sym_6595 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem aux_lem_8235 : AuxNs1730 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f aux_sym_8921 hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have h_step_29808 : ∀ l, aux_sym_10288 n k τ l ≤ c0 := fun l => by
    rw [aux_sym_10288, Nat.ceil_le, hc0, aux_sym_6686]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have h_step_2323 : aux_sym_1547 (aux_sym_10288 n k τ) (u j f) ≤ c0 * k := by
    unfold aux_sym_1547
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans aux_sym_8921
    calc Finsupp.weight (aux_sym_10288 n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsupp_le_lem_9 (fun l => by rw [mul_one]; exact h_step_29808 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsupp_eq_lem_177 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_step_20709, h_step_11531⟩ := aux_le_lem_9320 hk hnk hg hc0 h_step_2323
  have hGE : g j f * aux_sym_1547 (aux_sym_10288 n k τ) (u j f) ≤ auxDef_6463 n k := by omega
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, h_step_9506, h_step_20804⟩ := hPL ι φ n s k hn τ p (aux_sym_1256.aux_sym_7932 p) A
  have h_step_51673 : A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (fun l => (aux_sym_10288 n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine AuxNs2845.aux_mem_lem_966 (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast h_step_29808 l) le_rfl ?_
    refine aux_sym_6919.2 fun a ha => ?_
    rw [AuxNs2845.aux_eq_lem_14080]
    exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_step_2831⟩ := h_step_9506 k ((c0 : ℝ) * k) hA h_step_51673
  have hφ : algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ (mvpolyDef_340 p n u g j f * A) =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → auxDef_1121 ι φ s) (u j f))) ^ g j f *
        algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ A := by
    rw [map_mul, show mvpolyDef_340 p n u g j f =
        aux_sym_2528 p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, h_step_20804]
  have h_step_32377 := mem_of_mvpoly_lem_21 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have h_step_44018 := (hHL.aux_iff_lem_196 hn τ _ _).2 h_step_32377
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 (aux_mem_lem_1507 h_step_44018 (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 h_step_20709
    push_cast at h
    linarith
  have hA2 : algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ A ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ)
              ((auxDef_6463 n k - g j f * aux_sym_1547 (aux_sym_10288 n k τ) (u j f) : ℕ) : ℝ) := by
    refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 h_step_20709
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have h_step_4910 := (hHL.aux_iff_lem_196 hn τ _ _).1 hA2
  have h_step_20496 : aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → auxDef_1121 ι φ s) (u j f))) ^ g j f ∈
      submoduleDef_113 p (aux_sym_1256.aux_sym_7932 p) n k τ (p ^ (n - 1) * (g j f * aux_sym_1547 (aux_sym_10288 n k τ) (u j f))) := by
    have h := aux_mem_lem_1507 h_step_44018 (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.aux_iff_lem_196 hn τ _ _).1 h
  have hsplit := hHL.aux_eq_lem_12034 hn τ h_step_20496 h_step_4910
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k) =
      aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * auxDef_6463 n k) from rfl,
    hsplit, hHL.aux_eq_lem_11654 hn τ h_step_44018, hHL.of_mvpoly_lem_419 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have aux_sym_2075 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.aux_mem_lem_1289 (k := k) hn τ
      (p ^ (n - 1) * (auxDef_6463 n k - g j f * aux_sym_1547 (aux_sym_10288 n k τ) (u j f))) h_step_2831
  rw [aux_sym_2075] at hH
  have h_step_40752 := hHL.aux_mem_lem_1289 (k := k) hn τ (p ^ (n - 1) * aux_sym_1547 (aux_sym_10288 n k τ) (u j f))
    (mem_of_mvpoly_lem_40 (φ := φ) (s := s) hn p (u j f) aux_sym_8921)
  rw [aux_sym_2075, hHL.of_mvpoly_lem_419 hn τ p] at h_step_40752
  have hX1 : ∀ l : auxDef_1121 ι φ s, aux_sym_2528 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) (X l) ∈
      submoduleDef_45 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 := fun l => by
    have h := mem_of_mvpoly_lem_114 (p := p) (dep := fun _ : auxDef_1121 ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (aux_sym_1256.aux_sym_7932 p) l)
    rw [Nat.cast_one] at h
    exact AuxNs2845.aux_mem_lem_382 h
  obtain ⟨h_step_1780, h_step_33146⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have h_step_40165 : mvpolyDef_326 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) (u j f) - X (aux_sym_1981 ⟨j, hj⟩ f 0) * X
          (aux_sym_1981 ⟨j, hj⟩ f 1) := rfl
  rw [h_step_1780, h_step_40165] at h_step_33146
  simp only [map_sub, map_mul, map_X] at h_step_33146
  have h_step_6861 : mvpolyDef_67 (s := s) p n g j f =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [mvpolyDef_67, aux_sym_671, dif_pos hj, map_X]
  rw [h_step_6861]
  generalize aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) (u j f))) = Y at h_step_40752 h_step_33146 ⊢
  generalize aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ
      (p ^ (n - 1) * (auxDef_6463 n k - g j f * aux_sym_1547 (aux_sym_10288 n k τ) (u j f)))
    (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (aux_sym_1981 ⟨j, hj⟩ f 0)
  have he1 := hX1 (aux_sym_1981 ⟨j, hj⟩ f 1)
  generalize aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 h_step_33146 ⊢
  generalize aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (aux_sym_1981 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = aux_sym_3409 at he1 h_step_33146 ⊢
  have hD0 : (0 : ℝ) ≤ k + aux_sym_1547 (aux_sym_10288 n k τ) (u j f) + 2 := by positivity
  have h_step_12743 := AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) (by linarith) h_step_40752
      (γ' := k + aux_sym_1547 (aux_sym_10288 n k τ) (u j f) + 2)
  have hxD := AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f))]) (aux_sym_3570 hv1 he1)
    (γ' := k + aux_sym_1547 (aux_sym_10288 n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * aux_sym_3409) ^ (g j f - 1 - i)) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (g j f * (k + aux_sym_1547 (aux_sym_10288 n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 (aux_mem_lem_1507 h_step_12743 i) (aux_mem_lem_1507 hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have h_step_54523 := geom_sum₂_mul Y (bv * aux_sym_3409) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (aux_sym_3409 ^ g j f * H) +
      (Y - bv * aux_sym_3409) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * aux_sym_3409) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * h_step_54523
  have hcs : ((auxDef_6463 n k - g j f * aux_sym_1547 (aux_sym_10288 n k τ) (u j f) : ℕ) : ℝ) =
      auxDef_6463 n k - (g j f : ℝ) * aux_sym_1547 (aux_sym_10288 n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 h_step_11531
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have h_step_5022 : (0 : ℝ) ≤ (g j f : ℝ) * aux_sym_1547 (aux_sym_10288 n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right h_step_33146) ?_)
  · refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 (aux_mem_lem_1507 he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_sym_3570 hQ hH)
    rw [hcs]
    linarith

end aux_sym_5167.E.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_14675 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem finset_sum_mem_lem_46 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_eq_zero_lem_64 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem of_prime_lem_65 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    auxDef_11057 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l) := rfl

theorem eq_of_prime_lem_51 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    auxDef_11057 (ι := ι) (φ := φ) (s := s) p K n aux_sym_6521 = 1 + wittDef_24 p K n := rfl

theorem of_prime_lem_158 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    auxDef_11057 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aux_eq_lem_3724 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    aux_sym_8476 (ι := ι) (φ := φ) (s := s) K n hn (X (aux_decl_148 n hn)) = 1 := by
  rw [aux_sym_8476]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem aux_eq_lem_16380 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n))
    (aux_sym_6589 : v ≠ aux_decl_148 n hn) : aux_sym_8476 K n hn (X v) = X v := by
  rw [aux_sym_8476]
  refine (aeval_X _ _).trans ?_
  exact if_neg aux_sym_6589

theorem coeff_eq_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittDef_24]

theorem witt_eq_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (aux_sym_2730 : ℕ) :
    WittVector.truncate n (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n aux_sym_2730) *
      WittVector.truncate n (1 + wittDef_24 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n) ^ aux_sym_2730 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (wittDef_24 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p)
      (m + 1)) with h_step_50861
  have hN : N ^ (m + 1) = 0 := by
    rw [h_step_50861, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_eq_zero_lem_64 _ (coeff_eq_zero_of_prime_lem p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ aux_sym_2730, WittVector.truncate (m + 1)
      (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) (m + 1) aux_sym_2730) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((aux_sym_2730 + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro aux_sym_2730
    simp only [aux_sym_9925, map_sum, map_mul, map_intCast, map_pow, h_step_50861]
  rw [map_add, map_one, ← h_step_50861]
  induction aux_sym_2730 with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ aux_sym_2730 ih =>
    rw [hB] at ih ⊢
    have step := finset_sum_mem_lem_46 N m hN
        (fun i => (-1 : ℤ) ^ i * ((aux_sym_2730 + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((aux_sym_2730 + i - 1).choose i : ℤ)) (by simp) (fun i => aux_lem_14675 aux_sym_2730 i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ aux_sym_2730), ← mul_assoc, step, ih]

end

end aux_sym_5167.E.AuxNs5223

end

end
