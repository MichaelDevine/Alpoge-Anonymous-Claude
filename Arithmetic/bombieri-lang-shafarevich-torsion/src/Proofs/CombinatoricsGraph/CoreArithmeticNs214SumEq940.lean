module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph516

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace WalshCayleyExpander

section combinatorics_graph_prop_lem_1000
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : CoreArithmeticNs104 (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : CoreArithmeticNs2594}

lemma sum_eq_lem_940 {ν : (R → F) → N} (h : CoreArithmeticNs1426 Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : CoreArithmeticNs3798 z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : CoreArithmeticNs1426 Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (abs_eq_lem_82 hι (core_arithmetic_le_lem_1094 L)))
    (core_arithmetic_le_lem_1202 (c := 0) zero_le)).mono ((abs_eq_lem_82 (core_arithmetic_le_lem_1094 2) le_rfl).trans (core_arithmetic_le_lem_1202 (by omega))) le_rfl

lemma combinatorics_graph_le_lem_1416 : CoreArithmeticNs3798 z (card H + 4) (UniformBounds z H) :=
  (CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin (CoreArithmeticNs3798.IsAbelianHeightsLePred24 H)) (CoreArithmeticNs3798.IsAbelianHeightsLePred24 (Bool ⊕ Unit))).mono (by simp; omega)

lemma sum_le_lem_988 (h β ld : ℕ) (s : tensorLiouvilleDef_140) : combinatoricsGraphDef_360 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [combinatoricsGraphDef_360]

variable {r : (R → F) → ℕ} (hr : CoreArithmeticNs1426 Γ c r) (mvpolyPolyDef_504 : UniformBounds z H → R)
include hr

lemma sum_eq_lem_1598 : CoreArithmeticNs1426 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, IsCombinatoricsGraphLtPred12 β ld (r ω) (fun i => ω (mvpolyPolyDef_504 i)) i :=
  sum_eq_lem_940 hr mvpolyPolyDef_504 (fun i n t => if i.1.1 < n ∧ t = 1 then combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i.2) else 0) combinatorics_graph_le_lem_1416
    fun i n t => by split_ifs; exacts [sum_le_lem_988 .., zero_le]

lemma combinatorics_graph_eq_lem_188 (i : UniformBounds z H) : CoreArithmeticNs1426 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => IsTensorLiouvilleLtPred (IsCombinatoricsGraphLtPred12 β ld (r ω) fun i => ω (mvpolyPolyDef_504 i)) i :=
  sum_eq_lem_940 hr mvpolyPolyDef_504 (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i'.2) else 0) else 0) combinatorics_graph_le_lem_1416
    fun i n t => by split_ifs; exacts [sum_le_lem_988 .., zero_le, zero_le]

lemma abs_eq_lem_1462 (i : Option (Fin z × H)) : CoreArithmeticNs1426 Γ (2 * c + 2 * card H + 2000) fun ω => schemes_curves_prop_lem_1272 (r ω) (fun i => ω (mvpolyPolyDef_504 i)) i := by
  rcases i with _ | j
  · have h := (hr.card_le_of_mvpoly_poly_lem_20 mvpolyPolyDef_504 (fun i n t => ¬ i.1.1 < n ∧ t = 1) combinatorics_graph_le_lem_1416).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [schemes_curves_prop_lem_1272]
  · exact ((hr.mvpoly_poly_eq_lem_28 (CoreArithmeticNs1426.coreArithmeticDef_34 fun t => CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (mvpolyPolyDef_504 (j, t)))).map fun s => j.1 < s.1 ∧ ¬ IsCombinatoricsGraphIffPred32 s.2).mono
      (by simp; omega)

lemma combinatorics_graph_eq_lem_1868 (fl : G → Equiv.Perm H) (A : H → IsLogSumNeZeroPred6 𝓦.W H G β ld) (matrix_linear_eq_lem_2250 : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds z H ⊕ Option (Fin z × H)) : CoreArithmeticNs1426 Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => combinatoricsGraphDef_530 fl A matrix_linear_eq_lem_2250 (r ω) (fun i => ω (mvpolyPolyDef_504 i)) v i := by
  rcases i with i | i
  · exact (((hr.mvpoly_poly_eq_lem_28 (CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (mvpolyPolyDef_504 i))).mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_lem_188 (β := β) (ld := ld) hr mvpolyPolyDef_504 i)).map fun s =>
      coreArithmeticDef_592 (z := z) (core_arithmetic_eq_lem_258 fl) (fun v w => A i.1.2 (combinatoricsGraphDef_516 i.2) v fun l => w (l.map (matrix_linear_eq_lem_2250 v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((abs_eq_lem_1462 hr mvpolyPolyDef_504 i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (propIndicator (¬ s) : ConvexMeasureNs1494)).mono (by omega)
end combinatorics_graph_prop_lem_1000

section IsConvexMeasureExistsPred58
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {convexMeasureDef_462 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev combinatoricsGraphDef_502 (convexMeasureDef_462 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma combinatorics_graph_le_lem_2488 {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 U i) ω) : CoreArithmeticNs3170 σ convexMeasureDef_462 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma sum_le_lem_602 {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 U i) ω) (c : Bool) : absDef (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_le_lem_1546 {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, IsCombinatoricsGraphLePred68 (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, IsCombinatoricsGraphLePred68 (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, absDef fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (inj_sum_prod_exists_lem fun _ h => h.2).trans_eq (by simp only [sum_eq_lem_294]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (sum_eq_lem_1042 fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (sum_le_lem_602 h c)

lemma sum_le_lem_1490 {β ld : ℕ} {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, IsCombinatoricsGraphLtPred12 β ld (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_le_lem_1546 h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        IsCombinatoricsGraphLePred68 (r o) fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (sum_le_lem_454 _) 2).trans add_sq_le).trans ?_
        have := (sum_le_lem_976 (r := r o) fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize IsCombinatoricsGraphLePred68 (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end IsConvexMeasureExistsPred58

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def WittSubspaceNs412 {W Λ : Type} {z β : ℕ} (matrix_linear_eq_lem_2250 : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (matrix_linear_eq_lem_2250 v u (true, t)) = x (v + u.2) (matrix_linear_eq_lem_2250 (v + u.2) u (false, t))

theorem combinatorics_graph_exists_lem_94 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : CoreArithmeticNs3622) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (convexMeasureDef_462 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (matrix_linear_eq_lem_2250 : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.k < 𝒜.km →
    IsCombinatoricsGraphPropPred20 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V → (∀ o, CoreArithmeticNs1426 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb →
    (∀ κ, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 κ → ∑ o, (r o κ + 1) ≤ N') →
    AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V (fun κ a => propIndicator (q κ a ∧ ∀ o, WittSubspaceNs412 matrix_linear_eq_lem_2250 (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (IsCombinatoricsGraphLtPred34 : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ CoreArithmeticLawsNs 𝒜.P (𝒜.k + 1) 𝒜.f IsCombinatoricsGraphLtPred34 V' ∧
      (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ IsCombinatoricsGraphLtPred34 ω → CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 fun i => ω (ι i)) ∧ (∀ o, CoreArithmeticNs1426 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ IsCombinatoricsGraphLtPred34 ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      AbelianHeightsNs16 (𝒜.next 1) c' (N + c' * N') (CoreArithmeticNs3170 𝒜.σ₁ IsCombinatoricsGraphLtPred34) V' fun ω (a : X → Λ' → 𝒜.W) =>
        propIndicator (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, PolynomialRingsNs712 (combinatoricsGraphDef_280 fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε convexMeasureDef_462 V q r matrix_linear_eq_lem_2250 N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have matrix_linear_eq_lem_13028 : 𝒜.z ≤ 𝒜.Γ.matrix_linear_le_lem_4 c' := ((pow_one _).ge.trans core_arithmetic_le_lem_266).trans (core_arithmetic_le_lem_6024 (by omega))
  obtain ⟨V', hR', s1⟩ := AbelianHeightsNs16.matrix_linear_eq_lem_192 (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (matrix_linear_eq_lem_2250 (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      IsAbsSumProdNeZeroPred (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 t)) s else propIndicator (s = none))
    (fun κ a u => tensorLiouvilleDef_16 (u.2.1 < r u.1 κ)
      (IsAbsSumProdNeZeroPred (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl (A u.2.2) fun v t => a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using CoreArithmeticNs1322.core_arithmetic_eq_lem_36 𝒜.p)
    (fun κ a u s => by convert combinatorics_graph_eq_of_sum_lem_46 _ _ s) (fun κ a u b => combinatorics_graph_eq_zero_lem_624 _ _) h1
    ((Nat.mul_le_mul_left _ (core_arithmetic_le_lem_6024 (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ matrix_linear_eq_lem_13028).trans h2)
    (h.congr fun κ a => by simp only [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10, WittSubspaceNs412, Prod.forall])
  let mvpolyPolyDef_504 : X' → UniformBounds 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i => ω (mvpolyPolyDef_504 o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (sum_le_lem_476 _).trans (Nat.mul_le_mul_right _ (by omega))
  have h_eq_hyp_5700 : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (M o) := fun o => (sum_eq_lem_1598 ((hr o).comp Sum.inl) (mvpolyPolyDef_504 o)).mono (by omega)
  have s2 := AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_8 (𝒜 := 𝒜.next 1) (Q := Unit) (en := combinatoricsGraphDef_280 fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (PolynomialRingsNs1332 := fun ω a => propIndicator (q (fun i => ω (.inl i)) a)) ((CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs3798.IsAbelianHeightsLePred24 _) CoreArithmeticNs3798.fin).mono (by omega))
    ((CoreArithmeticNs3798.core_arithmetic_prop_lem_8 combinatorics_graph_le_lem_1416 (show CoreArithmeticNs3798 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [CoreArithmeticNs3798, Fintype.card_option]
      exact core_arithmetic_le_lem_4540 (c := 1 + card H) (c' := 0) (CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin (CoreArithmeticNs3798.IsAbelianHeightsLePred24 H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (h_eq_hyp_5700 o).map fun m => (∃ c, combinatoricsGraphDef_280 fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ combinatorics_graph_eq_lem_1868 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) ((hr o).comp Sum.inl) (mvpolyPolyDef_504 o) fl A matrix_linear_eq_lem_2250 v i)
    (fun _ o ω => sum_prod_lt_lem_2 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl A hA' matrix_linear_eq_lem_2250 (fun i => ω (mvpolyPolyDef_504 o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (combinatorics_graph_le_lem_2488 hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => combinatorics_graph_le_lem_2488,
    fun o => (h_eq_hyp_5700 o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (sum_le_lem_1490 hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [tensor_liouville_eq_zero_lem_10, Unique.forall_iff, id]; rfl

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
