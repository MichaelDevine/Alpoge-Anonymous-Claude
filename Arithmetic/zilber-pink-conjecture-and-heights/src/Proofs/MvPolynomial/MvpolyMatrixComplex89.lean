import Proofs.MvPolynomial.MvpolyMatrixRingHom43

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816 aux_decl_266)
open aux_sym_2962 (complexEventuallyNhdsDef_25)
variable {D : AuxStruct54} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y : aux_sym_3583 D.n ℝ}
  {u : aux_sym_3583 D.n ℝ → σ → ℂ} {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ}
theorem aux_lem_26616 (h : aux_sym_10665.aux_sym_5701 D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : aux_sym_10665.aux_sym_5701 D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ aux_sym_10665.aux_decl_156 D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem aux_lem_17114 (aux_sym_8370 : complexFinsetDef_15) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (h : aux_decl_960 D M w η) {p : Fin r → Prop} (b : ∀ i, p i → aux_sym_10665.aux_sym_5701 D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : aux_sym_2962.AuxStruct50 M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, aux_sym_8370 D M w r η T M0 aux_sym_7414 h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, aux_lem_5866 h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem complex_norm_ne_zero_of_mvpoly_lem [Fintype κ] (aux_sym_8370 : complexFinsetDef_15) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (W : AuxStruct23.aux_sym_7418 D M η w) (aux_sym_3336 : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, aux_sym_10665.aux_sym_5701 D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : aux_sym_3583 D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (aux_sym_2962.AuxStruct50 M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := aux_sym_376 j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : aux_sym_3583 D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) mvpoly_complex_lem_37
  have aux_sym_4243 : ∀ i, D.AuxStruct153 M (w * j) (θ · i) := fun i => aux_lem_7548 (of_complex_lem_757 t (aux_lem_1535 (aux_lem_5866 W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨aux_lem_17114 aux_sym_8370 M0 aux_sym_7414 ⟨h1, mul_pos W.1 aux_sym_3336, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => aux_lem_7548 (aux_lem_1535 aux_sym_4243 a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', aux_sym_838, aux_sym_2364⟩ := h4 i P p1
    exact ⟨P', aux_sym_838, fun y x => (p2 y x).trans (aux_sym_2364 ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end aux_sym_4729.aux_sym_6445.AuxNs3854
