import Proofs.WittVector.WittMvpolySubmodule93

noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section AuxNs4317

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem aux_sym_3449 {Q : AuxStruct4 K dep} {γ γ' : ℝ} (h : Q ∈ submoduleDef_45 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K 1 γ' :=
  (aux_sym_6919 (p := p)).2 fun a ha => ((aux_sym_6919 (p := p)).1 h a ha).trans hγ

private theorem aux_mem_lem_1404 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  simpa using aux_mem_lem_1507 (p := p) (ω := 1) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0

private theorem aux_eq_lem_3628 {S T C V : AuxStruct4 K dep} (hS : S ∈ submoduleDef_45 p dep K 1 1)
    (hT : T ∈ submoduleDef_45 p dep K 1 1) (hC : C ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 1) (a G : ℕ) :
    ∃ α β : AuxStruct4 K dep, α ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ submoduleDef_45 p dep K 1 2 := aux_sym_3449 (aux_sym_3570 hS hT) (by norm_num)
  have h_step_35719 : C * V ∈ submoduleDef_45 p dep K 1 2 := aux_sym_3449 (aux_sym_3570 hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST h_step_35719
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, aux_sym_3449 (aux_mem_lem_1507 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, aux_sym_3449 (aux_mem_lem_1507 hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G h_step_56091 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_step_44594, e₂⟩ := h_step_56091
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hS hα₁) ?_)
          (aux_sym_3449 (aux_sym_3570 h_step_35719 hα₂) ?_),
        Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hST hβ₁) ?_)
          (aux_sym_3449 (aux_sym_3570 hC h_step_44594) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem aux_eq_lem_1672 {B : AuxStruct4 K dep} (hB : B ∈ submoduleDef_45 p dep K 1 2) (N : ℕ) :
    ∃ γ : AuxStruct4 K dep, γ ∈ submoduleDef_45 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ submoduleDef_45 p dep K 1 2 :=
    Submodule.add_mem _ (aux_sym_3449 aux_mem_lem_1404 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (aux_sym_3449 hγ (by push_cast; linarith))
      (aux_sym_3449 (aux_mem_lem_1507 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem aux_eq_lem_7056 {S T C V : AuxStruct4 K dep} (hS : S ∈ submoduleDef_45 p dep K 1 1)
    (hT : T ∈ submoduleDef_45 p dep K 1 1) (hC : C ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : AuxStruct4 K dep, α ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ submoduleDef_45 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ submoduleDef_45 p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (aux_sym_3449 (aux_sym_3570 hS hT) (by norm_num))
      (aux_sym_3449 (aux_sym_3570 hC hV) (by norm_num))) (aux_sym_3449 aux_mem_lem_1404 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := aux_eq_lem_3628 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := aux_eq_lem_1672 hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (aux_sym_3449 hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem coeff_aeval_of_mvpoly_lem_10 (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (aux_sym_3790 p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      aux_sym_2528 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (AuxStruct4 K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (AuxStruct4 K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (aux_sym_2528 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (AuxStruct4 K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aux_sym_3790 p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, aux_sym_2528]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem finsupp_eq_lem_95 {n : ℕ} (hn : 0 < n) (v : aux_sym_384 fun _ : σ => n)
    (aux_sym_6589 : v.1.2 = 0) : aux_sym_377 p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_single, Pi.one_apply, one_mul, aux_sym_3308, aux_sym_6589, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_2 [Nontrivial K] {n : ℕ} (v : aux_sym_384 fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : AuxStruct4 K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem aux_mem_lem_727 [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : aux_sym_384 fun _ : σ => n) (aux_sym_6589 : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : AuxStruct4 K fun _ : σ => n) ∈ submoduleDef_45 p (fun _ : σ => n) K 1 1 :=
  (aux_sym_6919 (p := p)).2 fun b hb => by
    rw [finsupp_eq_lem_2, Finset.mem_singleton] at hb
    rw [hb, finsupp_eq_lem_95 hn v aux_sym_6589]

end AuxNs4317

variable {ι κ φ : Type} {n s k : ℕ}

theorem mvpoly_coeff_of_prime_lem (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : auxDef_12439 κ φ s) :
    ((mvpolyAevalDef_36 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _)
        (mvpolyDef_103 n k τ ρ u i)) :=
  coeff_aeval_of_mvpoly_lem_10 _ n _

theorem coeff_mem_of_mvpoly_prime_lem (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : auxDef_12439 κ φ s) :
    ((mvpolyAevalDef_36 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      aux_sym_5167.aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u) :=
          by
  let v : aux_sym_384 fun _ : auxDef_12439 κ φ s => n := ⟨(i, 0), hn⟩
  have aux_sym_8921 := finsupp_eq_lem_95 (p := p) hn v rfl
  have hsupp := finsupp_eq_lem_2 (p := p) (K := aux_sym_1256.aux_sym_7932 p) v
  have hk' : (1 : ℝ) ≤ auxDef_12524 k := by
    unfold auxDef_12524
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(aux_iff_lem_1923 (p := p)).2 ?_,
    (aux_sym_6919 (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, aux_sym_8921]
  · simpa [hsupp, aux_sym_8921] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

theorem aux_eq_lem_8232 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_6520 ι φ s => n),
      α ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧
      γ ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧
      1 = auxDef_12350 p _ n hn ^ a * α + aux_sym_2528 p _ _ (X (auxDef_11943 j f 0)) ^ G * β +
        ((mvpolyAevalDef_36 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (aux_sym_1256.aux_sym_7932 p)) p
  have : ExpChar (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l).coeff 0 =
      X (σ := aux_sym_384 fun _ : auxDef_6520 ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [aux_sym_3790, hn]
  let x : auxDef_6520 ι φ s → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n :=
    fun l => (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ submoduleDef_45 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) 1 1 := fun l => by
    simp only [x, hc]
    exact aux_mem_lem_727 hn _ rfl
  have hB : ((mvpolyAevalDef_36 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (auxDef_11943 j f 2) * x auxDef_3010 + x (auxDef_11943 j f 3) * x (auxDef_11943 j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p))
      (X (auxDef_11943 j f 2) * X auxDef_3010 + X (auxDef_11943 j f 3) * X (auxDef_11943 j f 0) - 1 :
        MvPolynomial (auxDef_6520 ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : auxDef_12350 p _ n hn = x auxDef_3010 := by
    rw [show x auxDef_3010 = _ from congrArg (· ^ p ^ (n - 1)) (hc auxDef_3010)]
    rfl
  have hV : aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (auxDef_11943 j f 0)) = x (auxDef_11943 j f 0) := by
    simp only [aux_sym_2528, aeval_X, x]
  rw [hV, hB, hT]
  exact aux_eq_lem_7056 (hx _) (hx _) (hx _) (hx _) a G

end aux_sym_4781.AuxNs1107
