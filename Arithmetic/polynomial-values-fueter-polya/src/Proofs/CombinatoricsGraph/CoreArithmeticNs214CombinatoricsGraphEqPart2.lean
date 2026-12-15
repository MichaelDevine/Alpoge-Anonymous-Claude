module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214SumEq940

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
variable {𝓦 : CoreArithmeticNs2594} {V P Λ Λ' U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

lemma combinatorics_graph_eq_lem_4072 {g : (V → Λ → 𝓦.W) → ConvexMeasureNs1494} (h : CoreArithmeticNs3162 N en n g) (e : Λ → Λ') :
    CoreArithmeticNs3162 N en n fun x : V → Λ' → 𝓦.W => g fun v l => x v (e l) := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  have he : ∀ (x : Λ' → 𝓦.W) (θ : Θ → 𝓦.W), (fun j => Sum.elim x θ (Sum.map e id j)) = Sum.elim (fun l => x (e l)) θ :=
    fun x θ => by ext (j | j) <;> rfl
  exact ⟨Θ, C, _, _, k, h, fun c w => A c fun j => w (j.map e id), h1, h2, fun c => CoreArithmeticNs2594.comp (h3 c) _,
    fun c x θ θ' H => by simp only [he]; exact h4 _ _ _ _ H, fun x => by simp only [he]; exact h5 _⟩

lemma combinatorics_graph_eq_of_sum_lem_56 {W : Type} [Fintype W] (Φ : (V → U ⊕ U₀ → W) → ConvexMeasureNs1494) :
    ∑ y, Φ y = ∑ y : V → U → W, ∑ y' : V → U₀ → W, Φ fun v => Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y => (fun v u => y v (.inl u), fun v u => y v (.inr u)),
    fun p v => Sum.elim (p.1 v) (p.2 v), fun y => by ext v (u | u) <;> rfl, fun _ => rfl⟩ _ _
    fun y => congrArg Φ (by ext v (u | u) <;> rfl)

lemma combinatorics_graph_prop_of_sum_lem_56 {g : (V → Λ ⊕ U₀ → 𝓦.W) → ConvexMeasureNs1494} (h : CoreArithmeticNs3162 N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z) (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → ConvexMeasureNs1494}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) * propIndicator (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, IsCoreArithmeticPropPred22 (U := U ⊕ (P × Fin z ⊕ Fin z)) (card V * (card U₀ + N)) f
      (fun w => PolynomialRingsNs712 en n (fun v s => w v (.inr (.inr (.inl s)))) ∧ T fun v u => w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := (combinatorics_graph_eq_lem_4072 h (Sum.map id e)).core_arithmetic_eq_zero_lem_8 hn hN
  let ρ : (Λ ⊕ U) ⊕ (P × Fin z ⊕ Fin z) → Λ ⊕ U ⊕ (P × Fin z ⊕ Fin z) := Equiv.sumAssoc ..
  refine ⟨fun v => Sum.elim (fun u => ∃ a, e a = u) (lv v), fun v c w => op v c fun l => w (ρ l),
    fun v c => CoreArithmeticNs2594.comp (h1 v c) _, ?_, fun x => ?_⟩
  · rw [mul_add]
    simp only [core_arithmetic_eq_lem_20748, Sum.elim_inl, Sum.elim_inr, add_assoc]
    rw [sum_add_distrib]
    refine add_le_add (sum_le_card_nsmul _ _ _ fun v _ => ?_) (le_trans (sum_le_sum fun v _ => ?_) h2)
    · exact (core_arithmetic_le_lem_2048 e fun u ⟨a, h⟩ => ⟨a, trivial, h⟩).trans_eq core_arithmetic_eq_zero_lem_552
    · rw [← add_assoc, ← core_arithmetic_eq_lem_20748 (lv v)]
      exact Nat.add_le_add_left (inj_sum_prod_exists_lem fun c hc h => hc (by rw [h]; rfl)) _
  have hi : Function.Injective (Prod.map (id : V → V) e) := Function.injective_id.prodMap e.injective
  rw [hf, ← sum_eq_lem_208, ← sum_exists_of_inj_lem_2 (0 : 𝓦.W) _ hi, combinatorics_graph_eq_of_sum_lem_56, ← sum_eq_lem_208]
  refine sum_congr rfl fun y _ => ?_
  have k := h3 fun v => Sum.elim (x v) fun u => y (v, u)
  have e1 : (fun v l => Sum.elim (x v) (fun u => y (v, u)) (Sum.map id e l)) =
      fun v => Sum.elim (x v) fun u => y (Prod.map id e (v, u)) := by ext v (l | l) <;> rfl
  have e2 : ∀ (y' : V → P × Fin z ⊕ Fin z → 𝓦.W) v, (fun l => Sum.elim (x v) (Sum.elim (fun u => y (v, u)) (y' v))
      (ρ l)) = Sum.elim (Sum.elim (x v) fun u => y (v, u)) (y' v) := fun y' v => by ext ((l | l) | l) <;> rfl
  simp only [e1] at k
  rw [k, sum_mul, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  simp only [e2, Sum.forall, Sum.elim_inl, Sum.elim_inr, ← tensor_liouville_eq_zero_lem_10, prod_mul_distrib, prod_eq_lem_438, Prod.forall,
    Prod.exists, Prod.map_apply, id, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Equiv.Perm H} {d β ld lam : ℕ}

abbrev MatrixLinearFramesNs (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

def IsCombinatoricsGraphPropPred30 {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Equiv.Perm H) (h_step_hyp_16454 : P₀ → Bool → H) (β C : ℕ) (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : CoreArithmeticNs2594) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p + 1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, IsCoreArithmeticPropPred22 (𝓦 := 𝓦) (U := MatrixLinearFramesNs z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W => propIndicator (∀ p (j : Fin z), j < al p →
        x (h_step_hyp_16454 p false) (cl p false j) = x (h_step_hyp_16454 p true) (cl p true j)))
      (fun w => PolynomialRingsNs712 (combinatoricsGraphDef_280 f₁) be (fun v s => w v (.inr (.inr (.inl s)))) ∧
        WittSubspaceNs412 (fun _ u t => Sum.inr (Sum.inl (u, t))) r w) lv op

lemma sum_exists_of_abs_lem {P₀ : Type} [Fintype P₀] {h_step_hyp_16454 : P₀ → Bool → H} {h : ℕ} (hC : ConvexMeasureGenNs f₁ d β ld lam)
    (hh : ∀ b u, #{p | h_step_hyp_16454 p b = u} ≤ h) : ∃ C : ℕ, ∀ al : P₀ → ℕ, ∃ (r : ℕ) (be : H × G₁ → ℕ),
    r ≤ C * (∑ p, al p + 1) ∧ (∀ p, be p ≤ C * (∑ p, al p + 1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2)) ≤
      2 * lam * h * ∑ p, al p ^ 2 + C ∧ IsCombinatoricsGraphPropPred30 f₁ h_step_hyp_16454 β C al r be := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, fun al => ?_⟩
  obtain ⟨r, be, h0, h1, h2, h3⟩ := hC (Σ p, Fin (al p)) (h_step_hyp_16454 ·.1 false) (h_step_hyp_16454 ·.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h0 h1 h3
  refine ⟨r, be, h0, h1, h2.trans ?_, fun 𝓦 Λ z cl hz hz' => ?_⟩
  · have k : ∀ b, ∑ u, absDef (fun t : Σ p, Fin (al p) => h_step_hyp_16454 t.1 b = u) ^ 2 ≤ h * ∑ p, al p ^ 2 := fun b => by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      refine (sum_le_sum fun u _ => (le_of_eq ?_).trans ((abs_sum_le_lem_126 (h_step_hyp_16454 · b = u) fun p => (al p : ℝ)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hh b u)) (sum_nonneg fun _ _ => by positivity)))).trans
        (le_of_eq ?_)
      · rw [sum_eq_lem_294, Fintype.sum_sigma]; simp [apply_ite Finset.card]
      · rw [← mul_sum, sum_comm]; simp
    nlinarith [Nat.mul_le_mul_left lam (add_le_add (k false) (k true))]
  obtain ⟨g, hg, he⟩ := h3 𝓦 Λ (fun t => cl t.1 false (t.2.castLE (hz _))) fun t => cl t.1 true (t.2.castLE (hz _))
  have hr := h0.trans hz'
  obtain ⟨lv, op, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := combinatorics_graph_prop_of_sum_lem_56 hg (fun p => (h1 p).trans hz') hz'
    (((Fin.castLEEmb hr).prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y => ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x => propIndicator (∀ p (j : Fin z), j < al p → x (h_step_hyp_16454 p false) (cl p false j) = x (h_step_hyp_16454 p true) (cl p true j)))
    fun x => by
      simp only [prod_eq_lem_438] at he
      refine Eq.trans (core_arithmetic_eq_lem_7614 ⟨fun h t => ?_, fun h p j hj => ?_⟩) (he x)
      exacts [h _ _ t.2.2, h ⟨p, j, hj⟩]
  refine ⟨lv, op, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.trans ?_, fun x => (linear_recurrence_eq_lem_320 x).trans (sum_congr rfl fun y _ => ?_)⟩
  · rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * β * card H) h0]
  · exact congrArg _ (core_arithmetic_eq_lem_7614 (and_congr Iff.rfl
      ⟨fun H u hu => H (⟨u.1, hu⟩, u.2), fun H q => H (q.1.castLE hr, q.2) q.1.2⟩))

lemma combinatorics_graph_eq_lem_4354 [Fact (2 ≤ z)] {Γ : CoreArithmeticNs104 (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T} (h : CoreArithmeticNs1426 Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : CoreArithmeticNs1426 Γ c fun ω => g (ν ω) (hp ω) :=
  (h.map fun s => if hs : p s then g s hs else g (ν 0) (hp 0)).congr fun ω => by simp [hp ω]

lemma combinatorics_graph_prop_lem_788 {P₀ : Type} [Fintype P₀] {h_step_hyp_16454 : P₀ → Bool → H} {C : ℕ} {norm_le_lem_972 : (P₀ → ℕ) → ℕ}
    {be : (P₀ → ℕ) → H × G₁ → ℕ} (hp : ∀ al, IsCombinatoricsGraphPropPred30 f₁ h_step_hyp_16454 β C al (norm_le_lem_972 al) (be al)) {𝒜 : CoreArithmeticNs3622} {X X' R Λ : Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) {c c₁ N N' : ℕ} {ArtinGaloisNs636 : (R → F) → Prop}
    {V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494} {q : (R → F) → (X → Λ → 𝒜.W) → Prop} {al : X' → (R → F) → P₀ → ℕ}
    (ho : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (al o)) {cl : X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1 : ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ 𝒜.z) (hN : ∀ ω, ArtinGaloisNs636 ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ N')
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => propIndicator (q ω a ∧ ∀ o p (j : Fin 𝒜.z), j < al o ω p →
      a (ε (o, h_step_hyp_16454 p false)) (cl o p false j) = a (ε (o, h_step_hyp_16454 p true)) (cl o p true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (μ : Λ → Λ') (mvpolyPolyDef_574 : H → (H × G₁) × Fin 𝒜.z → Λ')
      (matrix_linear_eq_lem_2250 : H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      AbelianHeightsNs16 𝒜 (c + c₁ + (2 * card H + 2 * β + card (H × G₁) + 9)) (N + card H * (2 * β * card H + 1) * N') ArtinGaloisNs636 V
        fun ω (a : X → Λ' → 𝒜.W) => propIndicator ((q ω (fun x l => a x (μ l)) ∧
          ∀ o, PolynomialRingsNs712 (combinatoricsGraphDef_280 f₁) (be (al o ω)) fun v s => a (ε (o, v)) (mvpolyPolyDef_574 v s)) ∧
          ∀ o, WittSubspaceNs412 matrix_linear_eq_lem_2250 (norm_le_lem_972 (al o ω)) fun v => a (ε (o, v))) := by
  choose lv op hg using fun o (s : P₀ → ℕ) (hs : (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z) =>
    hp s 𝒜.coreArithmeticDef_174 Λ 𝒜.z (cl o) hs.1 hs.2
  have hU : CoreArithmeticNs3798 𝒜.z (card H + 2 * β + card (H × G₁) + 6) (MatrixLinearFramesNs 𝒜.z β H G₁) :=
    (CoreArithmeticNs3798.core_arithmetic_prop_lem_8 (CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin (CoreArithmeticNs3798.IsAbelianHeightsLePred24 H)) (CoreArithmeticNs3798.IsAbelianHeightsLePred24 _)) (CoreArithmeticNs3798.core_arithmetic_prop_lem_8 (CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs3798.IsAbelianHeightsLePred24 _) CoreArithmeticNs3798.fin) CoreArithmeticNs3798.fin)).mono
      (by simp; omega)
  have s := AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_12 (Q := Unit) (PolynomialRingsNs1332 := fun ω a => propIndicator (q ω a)) (N' := card H * (2 * β * card H + 1) * N') hU
    (CoreArithmeticNs3798.fin.mono (by omega)) (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h))
    (fun _ o v u => combinatorics_graph_eq_lem_4354 (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => lv o s hs v u)
    (fun _ o v u => combinatorics_graph_eq_lem_4354 (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => op o s hs v u)
    (fun _ o ω => hg o (al o ω) ⟨h1 o ω, h2 o ω⟩)
    (fun ω hω => by rw [Fintype.sum_unique, ← mul_sum]; exact Nat.mul_le_mul_left _ (hN ω hω))
    (h.congr fun ω a => by simp only [Fintype.prod_unique, prod_eq_lem_438, tensor_liouville_eq_zero_lem_10])
  refine ⟨_, _, Sum.inl, fun v s => .inr (((), v), .inr (.inl s)), fun v u t => .inr (((), v), .inl (u, t)),
    (s.mono (by rw [Fintype.card_prod Unit, Fintype.card_unit]; omega) le_rfl).congr fun ω a => ?_⟩
  simp only [tensor_liouville_eq_zero_lem_10, Unique.forall_iff, forall_and, and_assoc]
  rfl

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
