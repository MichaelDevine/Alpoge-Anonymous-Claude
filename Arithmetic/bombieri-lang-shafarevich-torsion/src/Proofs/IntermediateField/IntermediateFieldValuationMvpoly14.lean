import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open Polynomial

def aux_sym_5800 (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem aux_sym_5800.const (k : ℕ) : aux_sym_5800 fun _ => k := ⟨k, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)⟩
theorem aux_sym_5800.aux_decl_6 : aux_sym_5800 fun W => W := ⟨1, fun _ _ => by simp⟩
theorem aux_sym_5800.mul {f g : ℕ → ℕ} : aux_sym_5800 f → aux_sym_5800 g → aux_sym_5800 fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem aux_sym_5800.pow {f : ℕ → ℕ} (k : ℕ) : aux_sym_5800 f → aux_sym_5800 fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
theorem aux_sym_5800.add {f g : ℕ → ℕ} : aux_sym_5800 f → aux_sym_5800 g → aux_sym_5800 fun W => f W + g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun W h => by
    have h1 := (ha W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (W ^ (a + b)) h
    rw [pow_succ]; show f W + g W ≤ _; omega⟩

def aux_sym_5701 (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem aux_sym_5701.mul {x y : ℝ} {a b : ℕ} (h : aux_sym_5701 x a) (h' : aux_sym_5701 y b) : aux_sym_5701 (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem aux_sym_5701.pow {x : ℝ} {a k m : ℕ} (h : aux_sym_5701 x a) (hk : k ≤ m) : aux_sym_5701 (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem aux_sym_5701.aux_sym_121 {m Y : ℕ} (h : m ≤ Y) : aux_sym_5701 m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem aux_sym_5701.aux_sym_5862 (Y : ℕ) : aux_sym_5701 (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem aux_sym_5701.aux_sym_105 (Y : ℕ) : aux_sym_5701 (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem aux_sym_5701.le {x : ℝ} {a b : ℕ} (h : aux_sym_5701 x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem aux_sym_378 (sg : cardSumDef) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, aux_sym_5629 y (G m t) = α t * c m t)
    (hF : ∀ m t, aux_sym_1037 y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (aux_sym_8407 : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (aux_sym_5629 y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← aeval_eq_of_mvpoly_lem_140, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B aux_sym_8407 (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (aux_sym_1037 y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem prod_le_of_valuation_finset_lem {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem lin_indep_lem_23 {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem aux_lem_998 {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem aux_lem_11527 {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (aux_sym_377 T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    lin_indep_lem_23 (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (aux_lem_998 (K := AuxNs187 T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (aux_sym_2301 T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

theorem aux_lem_16181 (p1 : aux_sym_918) (aux_sym_838 : aux_sym_7320) (sg : cardSumDef) (refl : mvpolyAevalProdDef_4) (ext : auxDef_10730) (h4 : aux_sym_9345) (aux_sym_10106 : aux_sym_515) (prim : intermediateFieldFinrankSumDef)
    (aux_sym_8326 : auxDef_11107) (aux_sym_1107 : derivationDef_32) (aux_sym_5143 : derivationMvpolyFinsetDef_3) : algHomCardDef_3 := by
  intro n
  obtain ⟨c₀, aux_sym_5143⟩ := aux_sym_5143
  let aux_sym_6232 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (aux_sym_6232 W + 1) * aux_sym_6232 W * (2 * aux_sym_6232 W) + aux_sym_6232 W ^ c₀
  let f2 : ℕ → ℕ := fun W => aux_sym_6232 W + (aux_sym_6232 W + (f1 W + 1) * aux_sym_6232 W)
  let h_step_53285 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let aux_sym_2616 : ℕ → ℕ := fun W => h_step_53285 W + ((h_step_53285 W + f2 W) * h_step_53285 W + aux_sym_6232 W * aux_sym_6232 W) + (aux_sym_6232 W + 1) * aux_sym_6232 W
  have aux_sym_768 : aux_sym_5800 aux_sym_6232 := (aux_sym_5800.const _).mul (aux_sym_5800.aux_decl_6.pow 3)
  have aux_sym_8407 : aux_sym_5800 f1 := (((aux_sym_768.add (aux_sym_5800.const 1)).mul aux_sym_768).mul ((aux_sym_5800.const 2).mul aux_sym_768)).add (aux_sym_768.pow c₀)
  have aux_sym_6691 : aux_sym_5800 f2 := aux_sym_768.add (aux_sym_768.add ((aux_sym_8407.add (aux_sym_5800.const 1)).mul aux_sym_768))
  have aux_sym_5482 : aux_sym_5800 h_step_53285 := (aux_sym_5800.aux_decl_6.pow _).mul aux_sym_5800.aux_decl_6
  obtain ⟨c, hc⟩ : aux_sym_5800 aux_sym_2616 := (aux_sym_5482.add (((aux_sym_5482.add aux_sym_6691).mul aux_sym_5482).add (aux_sym_768.mul aux_sym_768))).add ((aux_sym_768.add (aux_sym_5800.const 1)).mul aux_sym_768)
  refine ⟨c, ?_⟩
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O aux_sym_2706 B h_step_48209 hN hκ hx aux_sym_5952 hC hS hO hB aux_sym_4293
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (AuxNs187 T) L κ x
  rw [← h_step_48209] at he hu
  set u := ∑ i, (e i : L) * x i with h_step_12282
  have hi : IsIntegral (AuxNs187 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (AuxNs187 T) aux_sym_2706 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : aux_sym_377 T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have aux_sym_2527 : u ∈ aux_sym_2706 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_step_41757 : ∀ i, T i ∈ aux_sym_2706 := fun i => aux_sym_2706.algebraMap_mem ⟨T i, aux_sym_2301 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = aux_sym_6232 W := ⟨_, rfl⟩
  have aux_sym_3055 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have aux_sym_9490 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have aux_sym_4648 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans aux_sym_3055
  have h_step_39768 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have aux_sym_6212 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have aux_sym_6786 : aux_sym_4240 T u X₂ (2 ^ X) := (aux_sym_4240.aux_sym_39 Finset.univ fun i _ => (((aux_sym_4240.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((aux_sym_5701.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((aux_sym_5701.aux_sym_121 le_rfl).pow le_rfl).mul (aux_sym_5701.aux_sym_5862 X₂))).le (by omega))
  obtain ⟨sd, Δ, h_step_1397, -, ⟨b, aux_sym_6682, hb⟩, -⟩ := aux_sym_8326 _ L T hT u X₂ _ (aux_sym_6212 X) aux_sym_6786
  rw [hN'] at sd aux_sym_6682
  obtain ⟨a, Δ', rfl, h_step_49070⟩ := (aux_sym_838 _ Δ 0 0 0).2.2 h_step_1397
  obtain ⟨δ, hδ⟩ := aux_sym_1107 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using alg_hom_eq_of_intermediate_field_lem_6 aux_sym_2706
  have aux_sym_519 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (AuxNs187 T) aux_sym_2706 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (aux_sym_377 T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have aux_sym_2718 : ∀ m, mon m ∈ aux_sym_2706 := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_step_41757 i) _) (pow_mem aux_sym_2527 _)
  have sp : ∀ k ≤ N, aux_sym_4240 T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (aux_sym_6786.pow k).mono (Nat.mul_le_mul_right _ hk) ((aux_sym_5701.aux_sym_5862 X).pow (by omega)).2
  have aux_sym_10448 : ∀ m, aux_sym_4240 T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (aux_sym_4240.aux_decl_100 Finset.univ fun i _ => ((aux_sym_4240.aux_sym_353 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => aux_sym_6083 δ ext refl h4 aux_sym_10106 hT d0 d1 hN aux_sym_5952 hC hS hO hB g hg
    (Δ' ^ (2 * (aux_sym_2064 N t.1).card)) (mul_mem (aux_sym_2718 m) (pow_mem aux_sym_2527 t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (aux_sym_2064 N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (aux_sym_2064 N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (aux_sym_6212 _) (aux_sym_6212 _)) (aux_sym_6212 (f1 W))
    (((aux_sym_10448 m).mul (sp t.2 (t.2.2.le.trans aux_sym_519))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (aux_sym_2064 N t.1).card ≤ X := (card_lem_168 N t.1).trans (aux_sym_9490 _ _ _ (by omega) (by omega) (by omega))
      have hq : aux_sym_4958 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have aux_sym_5336 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have aux_sym_5555 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine aux_lem_804 (B := 1) (by positivity) ?_ r1 h_step_39768 (aux_sym_6212 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul aux_sym_5336 aux_sym_5555 (by positivity) (by positivity)
      have s1 := aux_sym_5143 _ L T hT δ 0 d0 d1 u X _ (aux_sym_2064 N t.1) (by omega) (aux_sym_6786.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := (aux_lem_29019 (e := p.1) (m := p.2)).1 hp
          have := aux_sym_9490 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((aux_sym_6682.pow (2 * (aux_sym_2064 N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((aux_sym_5701.aux_sym_105 X).pow (m := X) (by have := aux_sym_9490 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (aux_sym_5701.aux_sym_5862 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l aux_sym_4939 aux_sym_7803 aux_sym_2568 aux_sym_4641 using main
  have hκ' := aux_lem_1971 (aux_lem_30834 hT.1)
  have aux_sym_1713 : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_step_19782 : Fintype.card μ ≤ h_step_53285 W := by
    rw [aux_sym_1713, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, aux_sym_10669⟩ := aux_sym_378 sg (aux_lem_30834 hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.aux_sym_82 (ne_zero_of_mvpoly_lem_22 aux_sym_5952)))
    (fun t => hκ'.aux_sym_82 (by rw [map_pow]; exact pow_ne_zero _ (ne_zero_of_mvpoly_lem_22 h_step_49070))) aux_sym_7803 aux_sym_4641
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (aux_sym_4939 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (aux_sym_2568 m t)).2 s).trans (((aux_sym_5701.aux_sym_121 (Y := X) (by omega)).mul ((aux_sym_5701.aux_sym_121 (Y := X) (by omega)).mul
        ((aux_sym_5701.aux_sym_105 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [aux_sym_1713]; simpa using aux_sym_4293)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_step_10832 : Ψ ∈ aux_sym_2706 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (aux_sym_2718 m)
  have aux_sym_7216 : aux_sym_3635 T u ∈ aux_sym_2706 := by
    rw [aux_sym_3635, aeval_sum_eq_lem]; exact sum_mem fun i _ => mul_mem (aux_sym_2706.algebraMap_mem _) (pow_mem aux_sym_2527 i)
  have h_step_18000 : Ψ ≠ 0 := fun e => z0 (aux_lem_11527 hT.1 u D₀ z e)
  have h_step_35557 := aux_sym_4240.aux_sym_39 Finset.univ fun m _ => ((aux_sym_4240.aux_lem_279 (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast aux_sym_10669 m)).mul (aux_sym_10448 m)
  refine ⟨⟨Ψ * aux_sym_3635 T u, mul_mem h_step_10832 aux_sym_7216⟩, fun e => mul_ne_zero h_step_18000 (aux_ne_zero_lem_575 u) (congrArg Subtype.val e),
    (h_step_35557.mul sd).mono (le_of_eq (by ring)) ((((aux_sym_5701.aux_sym_121 h_step_19782).mul ((((aux_sym_5701.aux_sym_121 h_step_19782).mul (aux_sym_5701.aux_sym_5862 _)).pow h_step_19782).mul (aux_sym_5701.aux_sym_5862 _))).mul
      ((aux_sym_5701.aux_sym_105 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := of_mvpoly_lem_37 hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.aux_decl_142 δ hT.1 d0 d1
  have aux_sym_4387 : ∀ (g : L ≃ₐ[AuxNs187 T] L), ∀ a ∈ aux_decl_700 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.aux_decl_700 (mem_of_ring_hom_lem_37 (g : L →+* L) (eq_of_alg_hom_lem_170 g) ha))
  have aux_sym_7754 := prod_le_of_valuation_finset_lem (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => aux_sym_4387 _ _ aux_sym_6786.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ aux_decl_700 T := mul_mem h_step_35557.1 (pow_mem aux_sym_6786.1 i)
      obtain ⟨b, hb⟩ := d.aux_sym_138 hB M ⟨_, mul_mem h_step_10832 (pow_mem aux_sym_2527 i)⟩ fun σ => hO.aux_decl_700 (mem_of_intermediate_field_alg_hom_lem_2 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.aux_sym_597 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => aux_sym_4387 _ _ m1) hb fun k hk => ?_
      have e1 : aux_sym_687 δ (aux_sym_2064 N k) (Ψ * u ^ i) = ∑ m, (z m : L) * aux_sym_687 δ (aux_sym_2064 N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, eq_of_finset_lem_280 δ (δ.map_intCast _)]
      have e2 : aux_sym_687 δ (aux_sym_2064 N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (aux_sym_687 δ (aux_sym_2064 N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [eq_of_alg_hom_finset_lem_5 δ _ (eq_of_alg_hom_lem_238 δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.aux_sym_233 k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (le_of_valuation_lem_254 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, aux_sym_4847, hs⟩ := alg_hom_multiset_iff_lem (K := AuxNs187 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at aux_sym_4847
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), aux_sym_4847, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans aux_sym_7754
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (aux_sym_4387 _ _ aux_sym_6786.1)) ((O.valuation_le_one_iff _).1 (aux_sym_4387 (g' * g ι) _ aux_sym_6786.1))

end aux_sym_9078.aux_sym_3096
