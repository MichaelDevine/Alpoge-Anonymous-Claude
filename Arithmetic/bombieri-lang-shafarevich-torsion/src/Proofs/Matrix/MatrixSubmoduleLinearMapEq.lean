import Proofs.Matrix.MatrixFinrankSubmoduleDefs

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

open AuxNs1780

namespace aux_sym_5200

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem eq_of_complex_lem_164 (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem eq_of_complex_lem_156 (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  eq_of_complex_lem_164 f g u

theorem aux_lem_7938 (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem eq_of_complex_lem_978 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (aux_decl_454 e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold aux_decl_454
  rw [eq_of_complex_lem_164, eq_of_complex_lem_164]

theorem eq_of_complex_lem_67 (x x' : S →L[ℂ] S) (h : AuxStruct17 (aux_sym_261 x) (aux_sym_261 x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : AuxNs1780 S} {P₀ : AuxNs1780 S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem complex_eq_lem_212 (hI : P.ComplexStruct P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [AuxNs1780.Q] using hI.Q a b

theorem aux_lem_16657 (hI : P.ComplexStruct P₀ e e') : P₀.ComplexStruct P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem of_complex_lem_647 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : AuxNs6770 X u a) : AuxNs6770 X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem of_complex_lem_78 {X : Module.End ℂ S} {u a : Completion S} (hl : AuxNs6770 X u a) : AuxNs6770 X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem complex_eq_zero_lem_33 {X : Module.End ℂ S} {u a w : Completion S} (hl : AuxNs6770 X u a) (hw : AuxNs2332 X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem aux_lem_7365 (hd : P.d = P.aux_sym_310 + P.aux_sym_2528) {u : Completion S} (h : P.tendstoNhdsFilterDef u) : AuxNs6770 P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.aux_sym_310 (by simp)).add (h2 P.aux_sym_2528 (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem complex_eq_lem_234 (hσ : AuxStruct17 (aux_sym_261 P.σ) (aux_sym_261 P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [AuxNs1780.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← eq_of_complex_lem_67 _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def aux_sym_4960 {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem aux_eq_lem_16635 (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem eq_of_complex_lem_760 (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (aux_sym_4960 b β)) = matrixLinearMapComplexDef_8 b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem complex_sum_eq_lem_26 (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪aux_sym_4960 b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold aux_sym_4960
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem aux_lem_20450 (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * auxDef_10385 b x * B) i j = ⟪aux_sym_4960 b fun l => A l i, x.completion (aux_sym_4960 b fun l => B l j)⟫_ℂ := by
  rw [complex_sum_eq_lem_26, eq_of_complex_lem_760, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure aux_sym_8606 (P : AuxNs1780 S) (b : Fin r → Completion S) : Prop where
  aux_sym_6198 : AuxStruct17 (aux_sym_261 P.σ) (aux_sym_261 P.σ)
  sq : P.σ * P.σ = 1
  fr : P.AuxNs564 b
  solve : ∀ a ∈ P.AuxNs5091ᗮ, AuxNs2332 P.d' a → ∃ u, AuxNs6770 P.d u a
  aux_sym_6847 : ∀ u, co b u = 0 → u ∈ P.AuxNs5091ᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem aux_decl_173 (hK : normDef_6) (hSo : auxDef_1936) (hM : finrankComplexNormDef_3) (hP : P.auxDef_9438) (hb : P.AuxNs564 b) : aux_sym_8606 P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, h_step_21241, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (h_step_21241 u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem aux_sym_8606.aux_iff_lem_1589 (G : aux_sym_8606 P b) (u : Completion S) : AuxNs2332 P.d' u ↔ AuxNs2332 P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [complex_eq_lem_234 G.aux_sym_6198, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [complex_eq_lem_234 G.aux_sym_6198, h (P.σ s), neg_zero]

theorem aux_sym_8606.aux_mem_lem_2105 (G : aux_sym_8606 P b) (i : Fin r) : b i ∈ P.AuxNs5091 := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem aux_sym_8606.mem_of_complex_lem_125 (G : aux_sym_8606 P b) (β : Fin r → ℂ) : aux_sym_4960 b β ∈ P.AuxNs5091 :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.aux_mem_lem_2105 i)

theorem aux_sym_8606.eq_of_complex_lem_942 (G : aux_sym_8606 P b) (β : Fin r → ℂ) : co b (aux_sym_4960 b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem aux_sym_8606.split (G : aux_sym_8606 P b) {z : Completion S} (hz : AuxNs2332 P.d' z) : ∃ u, AuxNs6770 P.d u (z - aux_sym_4960 b (co b z)) := by
  refine G.solve _ (G.aux_sym_6847 _ ?_) fun s => ?_
  · rw [aux_eq_lem_16635, G.eq_of_complex_lem_942, sub_self]
  · rw [inner_sub_right, hz s, (G.mem_of_complex_lem_125 _).2 s, sub_zero]

theorem aux_sym_8606.aux_lem_23270 (G : aux_sym_8606 P b) {u a : Completion S} (hl : AuxNs6770 P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (complex_eq_zero_lem_33 hl (G.aux_mem_lem_2105 i).1)

theorem aux_sym_110 (G : aux_sym_8606 P b) (G₀ : aux_sym_8606 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : AuxNs2332 P.d' z) : co b₀ (f.completion z) = matrixLinearMapComplexDef_8 b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.aux_lem_23270 (of_complex_lem_647 f g h hu)
  rwa [map_sub, aux_eq_lem_16635, eq_of_complex_lem_760, sub_eq_zero] at this

theorem aux_eq_lem_35 (G : aux_sym_8606 P b) (G₀ : aux_sym_8606 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, AuxNs2332 P.d' (x.completion (b₁ j))) :
    matrixLinearMapComplexDef_8 b₀ b f * matrixLinearMapComplexDef_8 b b₁ x = matrixLinearMapComplexDef_8 b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (aux_sym_110 G G₀ f g h (hx j)) i
  rw [← eq_of_complex_lem_164] at h1
  exact h1.symm

theorem aux_lem_19319 (G : aux_sym_8606 P b) (G₀ : aux_sym_8606 P₀ b₀) (hI : P.ComplexStruct P₀ e e') {z : Completion S} (hz : AuxNs2332 P.d' z) :
    AuxNs2332 P₀.d' (e.completion z) := by
  rw [G₀.aux_iff_lem_1589]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, complex_eq_lem_212 hI]
  exact (G.aux_iff_lem_1589 z).1 hz _

theorem aux_decl_156 (G : aux_sym_8606 P b) (G₀ : aux_sym_8606 P₀ b₀) (hI : P.ComplexStruct P₀ e e') :
    (matrixLinearMapComplexDef_8 b b₀ e')ᴴ * auxDef_10385 b P.σ * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, AuxNs2332 P.d' (e'.completion (b₀ j)) := fun j => aux_lem_19319 G₀ G (aux_lem_16657 hI) (G₀.aux_mem_lem_2105 j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨aux_sym_8753, h2⟩ := G.split (hz j)
  have a1 := complex_eq_zero_lem_33 h1 ((G.aux_iff_lem_1589 _).1 (G.mem_of_complex_lem_125 (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (complex_eq_zero_lem_33 h2 ((G.aux_iff_lem_1589 _).1 (hz i)))
  have aux_sym_6438 := complex_eq_lem_212 (aux_lem_16657 hI) (b₀ i) (b₀ j)
  rw [eq_of_complex_lem_67 _ _ G.aux_sym_6198, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [aux_lem_20450]
  show ⟪aux_sym_4960 b (co b (e'.completion (b₀ i))), P.σ.completion (aux_sym_4960 b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination aux_sym_6438 - a1 - a2

theorem lam (hS : complexDef_524) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : AuxStruct301 L Λ h) (s₀ : AuxStruct301 L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have aux_sym_1028 : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := aux_sym_1028 L Λ
  have h2 := aux_sym_1028 h Λ
  have e1 : L * Λ - Λ * L = h := s.aux_sym_10223
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have h_step_32291 : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.aux_sym_10223
  have h_step_51946 : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, h_step_32291, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← h_step_51946]
    abel

end aux_sym_5200

open aux_sym_5200 in
theorem aux_lem_9905 : complexDef_524 → normDef_6 → auxDef_59 → auxDef_1936 → finrankComplexNormDef_3 → auxDef_181 := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := aux_decl_173 hK hSo hM hP hb
  have G₀ := aux_decl_173 hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, h_step_35766, h_step_46259, -⟩ := hK S P hP.1
  obtain ⟨-, m1, h_step_44839, -, -, -, h_step_16550, -⟩ := hM S P hP r b hb
  obtain ⟨-, h_step_3459, -, -, -, -, h_step_36731, -, -, h_step_11782, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, AuxNs2332 P.d' (e'.completion (b₀ j)) := fun j => aux_lem_19319 G₀ G (aux_lem_16657 hI) (G₀.aux_mem_lem_2105 j).2
  have hz₀ : ∀ j, AuxNs2332 P₀.d' (e.completion (b j)) := fun j => aux_lem_19319 G G₀ hI (G.aux_mem_lem_2105 j).2
  have h_step_27764 : matrixLinearMapComplexDef_8 b₀ b e * matrixLinearMapComplexDef_8 b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [aux_eq_lem_35 G G₀ e e hI.d b₀ e' hz, h1]
    exact h_step_3459
  have h_step_46941 : matrixLinearMapComplexDef_8 b b₀ e' * matrixLinearMapComplexDef_8 b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [aux_eq_lem_35 G₀ G e' e' (aux_lem_16657 hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (aux_sym_4960 b fun l => matrixLinearMapComplexDef_8 b b₀ e' l j) := fun _ => rfl
  have aux_sym_4629 : ∀ y ∈ P.aux_sym_299, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b y * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ (aux_decl_454 e e' y) := by
    intro y hy y' h
    have h1 : matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b y = matrixLinearMapComplexDef_8 b₀ b (e ∘L y) :=
      aux_eq_lem_35 G G₀ e e hI.d b y fun j => (keep y hy _ (G.aux_mem_lem_2105 j)).2
    rw [h1]
    exact aux_eq_lem_35 G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, h_step_27764, h_step_46941, aux_decl_156 G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (matrixLinearMapComplexDef_8 b₀ b e) (matrixLinearMapComplexDef_8 b b₀ e')
    rw [h_step_27764, h_step_46941, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : AuxNs2332 P.d' (s : Completion S) := (G.aux_iff_lem_1589 _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.aux_sym_9194 t s
      rw [hs] at this
      simpa [AuxNs1780.Q] using this
    have := aux_sym_110 G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : auxDef_10385 b₀ P₀.σ * (matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b y * matrixLinearMapComplexDef_8 b b₀ e') =
        (matrixLinearMapComplexDef_8 b b₀ e')ᴴ * auxDef_10385 b (P.σ * y) * matrixLinearMapComplexDef_8 b b₀ e' := by
      rw [← aux_decl_156 G G₀ hI, ((h_step_44839 _ h_step_35766).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matrixLinearMapComplexDef_8 b b₀ e') (matrixLinearMapComplexDef_8 b₀ b e), h_step_46941, Matrix.one_mul]
    rw [h1, aux_lem_20450, eq_of_complex_lem_156, eq_of_complex_lem_156, eq_of_complex_lem_978, hr i, hr j, aux_lem_7938 e' e hI.left, complex_eq_lem_212 hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := of_complex_lem_647 e e hI.d (of_complex_lem_78 hu)
    rw [neg_sub, map_sub, aux_lem_7938 e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [eq_of_complex_lem_978, hr j, aux_lem_7938 e' e hI.left]
    have := of_complex_lem_647 e e hI.d (aux_lem_7365 hd ((st _).1.1 (keep y hy _ (G.mem_of_complex_lem_125 fun l => matrixLinearMapComplexDef_8 b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.L * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.L := by
      rw [aux_sym_4629 P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.aux_sym_5268.eq s]
      have := (h_step_11782 P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.h * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.h := by
      have h0 : aux_sym_261 P.h * P.d - P.d * aux_sym_261 P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : aux_decl_454 e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [aux_sym_4629 P.h h_step_46259 (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ h_step_46941 _ _ _ _ _ _ h_step_16550 h_step_36731 hL hh⟩

end aux_sym_7646.aux_sym_8701
