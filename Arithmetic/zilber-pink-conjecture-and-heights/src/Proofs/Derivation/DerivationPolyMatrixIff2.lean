import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 Matrix Polynomial
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem iff_of_ring_hom_lem_4 {χ : κ' →+* κ} : AuxNs6552 χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem aux_lem_4247 {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => AuxNs462.T.mem_of_alg_hom_lem_6 h O, AuxNs462.T.aux_lem_19363⟩
theorem aux_sym_4537 {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (aux_sym_226 O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (aux_iff_lem_1376.1 e).2.1 (a.2 i)⟩

theorem aux_sym_7617 (G : AuxStruct77 m V p) (R : aux_sym_6687 r) (cp : m.auxDef_5809 V) {j : ℕ} {b : κ} (d : aux_sym_9604 r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, aux_mem_lem_1971 G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (aux_lem_4247 r).2 fun O o => by
  obtain ⟨l, aux_sym_7933, l1, aux_sym_1247⟩ := aux_sym_4537 O (fun i => r (aux_sym_5491 m V i)) (aux_lem_10239 R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := aux_sym_3204 G cp (.id κ) _ (fun a _ => o a) aux_sym_1247 l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := aux_decl_721 (O := O.toSubring) (.id κ) _ (fun a _ => o a) aux_sym_1247 a
  rw [(aux_iff_lem_1636 R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, aux_sym_7933] using mul_mem (aux_lem_43 (by rw [map_pow, k, one_pow]) this) (pow_mem (o (aux_sym_5491 m V l)) j)

theorem aux_sym_5256 (aux_sym_3555 : auxDef_7453) (aux_sym_10648 : AuxNs6120) : auxDef_2537 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp h_step_23813 χ g
  have aux_sym_8087 := fun c hc I => aux_sym_3555 T m m V p κ κ r r G G R R can c hc I ⟨_, aux_mem_lem_1971 G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := aux_lem_7318 G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := aux_lem_7318 G' R'
  obtain ⟨D₀, d₀⟩ := aux_sym_8087 c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := aux_sym_3555 T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (aux_eq_lem_3719 (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (aux_eq_lem_3719 (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, aux_mem_lem_31 G I₀⟩ * (of fun i b => D₀ i (χ (r' (aux_sym_5491 m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, aux_mem_lem_31 G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, aux_sym_10287 p r c I D → ∀ I', θ * χ (r' ⟨_, aux_mem_lem_31 G' I'⟩) =
      r ⟨_, aux_mem_lem_31 G I⟩ * (of fun i b => D i (χ (r' (aux_sym_5491 m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := aux_sym_1457 d (.id κ) D₀ fun b => χ (r' (aux_sym_5491 m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, aux_mem_lem_31 G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, aux_mem_lem_31 G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, aux_sym_1457 d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have h_step_53478 : aux_sym_9604 r 0 θ := e₀ ▸ aux_lem_31822 (aux_lem_29117 (aux_lem_15369 (aux_lem_23440 I₀)) (zero_mul T.k ▸ aux_lem_4457 (det_of_matrix_lem_22 fun i b =>
    aux_lem_1523 d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (of_ring_hom_lem_117 R g (aux_lem_15369 (aux_lem_23440 I₁)))
  refine ⟨θ, ?_, h_step_53478, fun j => aux_sym_7617 G R cp (aux_lem_29117 h_step_53478 (g.1 j)) fun c hc I => (aux_sym_10648 T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => iff_of_ring_hom_lem_4.1 g.2.1 (r (aux_sym_5491 m V (I₀ b)))
    have := aux_sym_1457 d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := aux_sym_8087 c hc I (aux_iff_lem_1376.1 u).1
  have aux_sym_572 : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, aux_mem_lem_1971 G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    aux_lem_43 (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have h_step_41795 : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', aux_sym_8407, aux_sym_6691⟩ := f y a
    have := aux_sym_572 i b
    rw [← aux_sym_6691, Derivation.leibniz] at this
    exact aux_lem_43 aux_sym_8407 (by simpa using sub_mem this (mul_mem a (aux_sym_572 i b')))
  rw [aux_eq_lem_3719 G] at u
  obtain ⟨l, aux_sym_7933, l1, aux_sym_1247⟩ := aux_sym_4537 O (fun i => χ (r' (aux_sym_5491 m' V i))) ((aux_lem_10239 R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (aux_lem_3202 (o _) (o _) (aux_lem_3202 (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : aux_sym_9604 r 0 _ := aux_lem_31822 (aux_lem_15369 (a := aux_sym_5491 m V (I 0)) (m.aux_sym_7014 _)) (g.1 l)
  generalize r (aux_sym_5491 m V (I 0)) / χ (r' (aux_sym_5491 m' V l)) = t at l1 aux_sym_1247 t0
  obtain ⟨-, -, I', -, k⟩ := aux_sym_3204 G' h_step_23813 χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) aux_sym_1247 l l1
  refine aux_lem_43 k ?_
  convert mul_mem (mul_mem (aux_sym_1247 j) (o ⟨_, aux_mem_lem_31 G I⟩)) (pow_mem (det_lem_55 (A := of fun i b => D i (χ (r' (aux_sym_5491 m' V (I' b))) * t))
    fun i b => h_step_41795 i _ (aux_sym_1247 _)) T.k) using 1
  rw [det_eq_lem_60 d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (aux_sym_5491 m' V j)) * key d I'

end aux_sym_6671.AuxNs64.P
