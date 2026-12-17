import Proofs.Padic.PadicMatrixDetLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 IsUltrametricDist Filter Topology
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open W (aux_sym_8415 aux_sym_816 auxDef_194)
open aux_sym_7836 (aux_sym_10647)
variable {n N : ℕ} {D₀ D : AuxStruct54} {ι α : aux_sym_3340 D₀ D} {β : aux_sym_5046 n ℚ}
theorem eq_of_matrix_lem_899 {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : aux_sym_3042 K (c • A) = (c : K) • aux_sym_3042 K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem aux_lem_26529 (h : aux_sym_10647 N β) : aux_sym_10647 N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem aux_lem_23151 {M : ℕ} (h : aux_sym_10647 N β) (d : N ∣ M) (p : 0 < M) : aux_sym_10647 M β := by
  obtain ⟨k, rfl⟩ := d
  have e : aux_sym_7836.aux_sym_3395 ((k : ℤ) • 1) = (k : ℚ) • (1 : aux_sym_5046 n ℚ) := (aux_lem_22779 _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ aux_lem_16410 h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem submodule_eq_lem_34 (x : aux_sym_1042 ι) {Y : ℕ} (b : aux_sym_8415 D₀ D ι 1 Y)
    (s : ∀ a, aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ ι *ᵥ aux_sym_7755 x}) {β : aux_sym_5046 D.n ℚ} (a : D.Hom D β)
    (l : β ∈ aux_decl_292 D.L ℚ) (d : aux_sym_10647 N β) : aux_sym_8415 D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.auxDef_2239 D₀, ∃ ω' ∈ W.auxDef_2239 D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ (β * ι) *ᵥ aux_sym_7755 x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ aux_decl_138 D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, aux_iff_lem_389.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have aux_sym_9054 : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : aux_sym_2902.aux_sym_3395 (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, aux_sym_9054⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.aux_sym_2211.mul a.1, fun y u =>
    aux_eq_lem_8987 β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, aux_sym_9054, fun ω w => (x.aux_sym_5619 w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, aux_iff_lem_1560.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, aux_sym_3892.1 q, c X q v⟩
  · rw [show (N : ℚ) • aux_sym_7755 v = β.mulVecLin.restrictScalars ℤ (aux_sym_7755 (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [aux_eq_lem_11509, show aux_sym_2902.aux_sym_3395 B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (aux_mem_lem_2545 q) _⟩
theorem aux_sym_373 {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.AuxNs171} {C : D.AuxNs171} {k : AuxStruct297} {m : ℕ} {𝔥 : aux_sym_6650 D.n ℚ_[l]} {ε : aux_sym_5046 D.n ℚ_[l]}
theorem of_norm_lem_51 {d j c : ℕ} (h : aux_sym_10647 (d * l ^ j) β) (a : ‖aux_decl_38 ℚ_[l] β‖ ≤ l ^ c) (b : ‖aux_decl_38 ℚ_[l] β⁻¹‖ ≤ l ^ c) : aux_sym_10647 (d * l ^ c) β := by
  have q : ∀ (β : aux_sym_5046 n ℚ) A, aux_sym_7836.aux_sym_3395 A = ((d * l ^ j : ℕ) : ℚ) • β → ‖aux_decl_38 ℚ_[l] β‖ ≤ l ^ c → ∃ A, aux_sym_7836.aux_sym_3395 A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => PadicMatrixNs4.int (l := l) (aux_lem_31101 PadicMatrixNs4.aux_sym_17 (j := j) (A := (l ^ c : ℤ) • A) ((aux_lem_22779 _ _).trans (by
      rw [show aux_sym_364 ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [aux_eq_lem_5473, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (aux_sym_17 c), z, A', B', f, f'⟩
theorem aux_eq_lem_1215 (aux_sym_4002 : auxDef_5492) (a : D₀.Hom D α) {σ y u u'} {g : aux_sym_5046 D₀.n ℚ_[l]} {g' : aux_sym_5046 D.n ℚ_[l]} (p : C₀.AuxNs1714 σ y y u) (q : C.AuxNs1714 σ (aux_sym_816 α y) (aux_sym_816 α y) u')
    (t : AuxNs6770 u g) (t' : AuxNs6770 u' g') : ∃ β : aux_sym_3340 D₀ D, D₀.Hom D β ∧ aux_sym_816 α y = aux_sym_816 β y ∧ g' * aux_sym_3042 ℚ_[l] α = aux_sym_3042 ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := aux_sym_4002 D₀ D C₀ C σ α y y _ u u' a p q
  have := (aux_sym_7292.mul t' (.const A)).eq ((aux_sym_7292.const B).mul t) fun j => c _ (aux_sym_17 j)
  rw [← aux_eq_lem_2241, ← aux_eq_lem_2241, e, e', eq_of_matrix_lem_899, eq_of_matrix_lem_899, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem aux_eq_lem_8399 (aux_sym_4002 : auxDef_5492) (aux_sym_3795 : auxDef_306) (aux_sym_8421 : aux_sym_3388) (x : aux_sym_1042 ι) (a : D₀.Hom D ι) {y} (aux_sym_4243 : Top.AuxNs781 D₀ (D₀.aux_decl_364 y)) (h : C₀.AuxStruct101 k y) {g' : aux_sym_5046 D.n ℚ_[l]}
    (m : g' ∈ aux_sym_6952 l C k (aux_sym_816 ι y)) : ∃ g ∈ aux_sym_6952 l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (aux_sym_8421 D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := aux_exists_lem_238 (l := l) p
  have m' : g ∈ aux_sym_6952 l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := aux_eq_lem_1215 aux_sym_4002 a p q t t'
  obtain rfl := aux_lem_11449 aux_sym_4243 (aux_eq_lem_6709 a.1 b.1 r) fun ω w => (x.aux_sym_5619 w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show aux_sym_3042 ℚ_[l] _ = aux_sym_3042 ℚ_[l] _ by
      have : aux_sym_3042 ℚ_[l] (β * ω) * g = aux_sym_3042 ℚ_[l] (ω' * β) * g :=
        calc aux_sym_3042 ℚ_[l] (β * ω) * g = aux_sym_3042 ℚ_[l] β * (g * aux_sym_3042 ℚ_[l] ω) := by
              rw [eq_of_matrix_lem_643, Matrix.mul_assoc, show g * aux_sym_3042 _ ω = aux_sym_3042 _ ω * g from aux_lem_11543 aux_sym_3795 m' ω w]
          _ = g' * aux_sym_3042 ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, eq_of_matrix_lem_643]
          _ = _ := by rw [s.2, eq_of_matrix_lem_643, ← Matrix.mul_assoc, show g' * aux_sym_3042 _ ω' = aux_sym_3042 _ ω' * g' from aux_lem_11543 aux_sym_3795 m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← eq_of_matrix_lem_643]
      simpa only [Matrix.mul_assoc, (aux_lem_273 (aux_lem_3888 m').1).1, Matrix.mul_one] using congrArg (fun A : aux_sym_9930 D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.aux_eq_lem_10596 (aux_iff_lem_606.1 (aux_lem_11543 aux_sym_3795 m')) (aux_iff_lem_606.1 (aux_lem_11543 aux_sym_3795 m)) e⟩
theorem aux_sym_2804 (m0 : aux_sym_67) {y} (h : ∀ g ∈ aux_sym_6952 l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : AuxNs181 C k y u) :
    ∀ γ ∈ aux_decl_973 m 𝔥, ∃ γ' ∈ aux_decl_973 m 𝔥, aux_sym_2711 N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := aux_exists_lem_238 (l := l) r
  obtain ⟨x', v, r', c⟩ := (auxDef_13783 C).tot N σ y y u p d r _ (aux_sym_9938 w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (auxDef_13783 C) σ y y u r).2.1 γ w.1 x' v r'
  have e := aux_lem_30736 (aux_sym_6724 (aux_lem_4726 c) aux_sym_6933) (c' N p)
  obtain ⟨g, k, rfl⟩ := aux_eq_lem_7210 (aux_lem_3888 ⟨u, q, t⟩)
  have gp : g ∈ AuxStruct26 m D.L 𝔥 := ⟨k, aux_lem_17999 (h _ ⟨u, q, t⟩)⟩
  have s := (aux_sym_10707 (by positivity)).2 (norm_le_lem_88 r t p d' aux_sym_6933)
  have o : (primeDef_95 l β * g)⁻¹ * (g * primeDef_95 l γ) ∈ AuxStruct26 m D.L 𝔥 := mem_of_norm_lem_9 (mul_mem (aux_mem_lem_938 b) k) (mul_mem k (aux_mem_lem_938 w.1)) (by
    rw [Units.val_mul, Units.val_mul, aux_eq_lem_16539, aux_eq_lem_16539]
    refine aux_sym_9805 (aux_sym_9805 ?_ ((aux_sym_10707 (by positivity)).2 (norm_iff_lem_24.1 (aux_sym_9260 d' e)))) ?_
    · rw [aux_eq_lem_6734, ← sub_mul]; exact (aux_sym_10648 (nz γ.1) _).trans s
    · rw [aux_eq_lem_6734, ← mul_sub]; exact (aux_sym_1545 (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show primeDef_95 l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * primeDef_95 l γ * ((primeDef_95 l β * g)⁻¹ * (g * primeDef_95 l γ))⁻¹ * g⁻¹ = primeDef_95 l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem aux_mem_lem_1743 {γ : aux_sym_5527 D.n} (w : γ ∈ D.aux_sym_5807 3) {x} (h : x ∈ D.X) {g} (m : g ∈ aux_sym_6952 l C k (aux_sym_47 γ x)) :
    aux_sym_10578 l γ⁻¹.1 * (g * aux_sym_10578 l γ.1) ∈ aux_sym_6952 l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => aux_sym_6933⟩) r)
    ((C.one _ (aux_sym_9938 w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324], fun _ _ => aux_sym_6933⟩)⟩,
    (aux_sym_7292.const _).mul (aux_sym_7292.mul t (.const _))⟩
variable (l) in
theorem aux_eq_lem_11985 (ul : primeCoprimeDef_9) (x : aux_sym_1042 ι) (a : D₀.Hom D ι) {γ : aux_sym_5527 D₀.n} (w : γ ∈ D₀.aux_sym_5807 3) : ∃ γ' : aux_sym_5527 D.n, aux_sym_6929.aux_sym_9587 γ' ∈ aux_sym_6929.Q D ∧
    (aux_sym_6929.aux_sym_9587 γ').1 * ι = ι * aux_sym_7836.aux_sym_3395 γ.1 ∧ (primeDef_95 l γ').1 = x.ex _ (aux_sym_10578 l γ.1) := by
  have q := aux_mem_lem_1136 ul w
  have i := x.aux_eq_lem_7269 q (aux_eq_lem_10532 γ).1
  have e := fun A => x.aux_eq_lem_8174 (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have aux_sym_3129 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (aux_sym_7836.aux_sym_3395 γ.1) * ι = ι * aux_sym_7836.aux_sym_3395 γ.1 := x.aux_eq_lem_16650 q
  have e' : (aux_sym_6929.aux_sym_9587 ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (aux_sym_7836.aux_sym_3395 γ.1) := e _
  refine ⟨_, aux_lem_15541 (e' ▸ aux_lem_16080 (x.aux_lem_8271 q (aux_mem_lem_1615 two_pos w).1.1) i (a.2 _ aux_sym_3129) ?_) (e' ▸ x.aux_mem_lem_2058 q), e' ▸ r,
    (aux_eq_lem_16539 _).trans (x.aux_eq_lem_8174 (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = aux_sym_816 ι D₀.y₀ from rfl, ← aux_eq_lem_8987, r, aux_eq_lem_8987, aux_eq_lem_450]
  exact a.2 _ (aux_sym_9938 w aux_sym_3129)
theorem mem_of_norm_lem_2 {c : ε ∈ aux_decl_138 D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : aux_sym_3383 l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    aux_sym_6966 c i u ∈ AuxStruct26 m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (aux_sym_6966 c i u).1 - 1 from show _ = aux_sym_2 ε _ - 1 by rw [aux_sym_2]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := aux_lem_8628 (d.trans_lt (pow_lt_one₀ aux_sym_6612.le aux_decl_167 z.ne'))
  exact ⟨⟨aux_lem_4978 c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, of_norm_lem_24 (AuxStruct26 m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem aux_lem_2095 (c : ε ∈ aux_decl_138 D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : aux_sym_6929.aux_sym_5566 D.n} {γ : aux_sym_5527 D.n}
    {ν g W v : auxDef_144 D.n l} {κ G : aux_sym_5046 D.n ℚ_[l]} {j d s : ℕ} (aux_sym_5581 : b ∈ aux_sym_6929.Q D) (aux_sym_626 : t ∈ aux_sym_6929.Q D) (aux_sym_576 : aux_sym_6929.aux_sym_9587 γ ∈ aux_sym_6929.Q D) (t1 : t ≠ 1)
    (aux_sym_3338 : aux_sym_10647 (l ^ j) b.1) (nb : ‖aux_decl_38 ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖aux_decl_38 ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : aux_sym_10647 d t.1) (z : 0 < m) (aux_sym_4182 : m ≤ j)
    (aux_sym_5336 : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (aux_sym_5555 : aux_decl_38 _ b.1 = κ * G) (aux_sym_3657 : aux_decl_38 _ b.1 * ε = κ * ε) (e : primeDef_95 l γ = ν * g * W * v)
    (hν : ν ∈ aux_sym_3383 l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ aux_sym_3383 l D.L) (aux_sym_6909 : g ∈ AuxStruct26 m D.L 𝔥) (aux_sym_3836 : Commute v (aux_sym_6929.aux_sym_8265 l t))
    (aux_sym_2926 : ∀ T ∈ ({W * aux_sym_6929.aux_sym_8265 l t * W⁻¹, (W * aux_sym_6929.aux_sym_8265 l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * aux_sym_6929.aux_sym_9587 γ * t * (b * aux_sym_6929.aux_sym_9587 γ)⁻¹ ∈ aux_sym_687 m 𝔥 (W * aux_sym_6929.aux_sym_8265 l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', aux_sym_7635, -⟩ := aux_lem_8628 (aux_sym_5336.trans_le norm_le_lem_312)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ aux_sym_7635
  obtain rfl : G = (κ⁻¹ * aux_sym_6929.aux_sym_8265 l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 aux_sym_5555).symm
  have q : aux_sym_6929.aux_sym_8265 l (b * aux_sym_6929.aux_sym_9587 γ * t * (b * aux_sym_6929.aux_sym_9587 γ)⁻¹) = aux_sym_6929.aux_sym_8265 l b * ν * g * (W * aux_sym_6929.aux_sym_8265 l t * W⁻¹) * (aux_sym_6929.aux_sym_8265 l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show aux_sym_6929.aux_sym_8265 l (aux_sym_6929.aux_sym_9587 γ) = _ from e, mul_assoc _ _ (aux_sym_6929.aux_sym_8265 l t), mul_assoc _ v, aux_sym_3836.eq]
    group
  have n1 : ‖(aux_sym_6929.aux_sym_8265 l b * ν * (aux_sym_6929.aux_sym_8265 l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (aux_sym_6929.aux_sym_8265 l b * ν * (aux_sym_6929.aux_sym_8265 l b)⁻¹).1 - 1 = aux_decl_38 _ b.1 * (ν.1 - 1) * aux_decl_38 _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (aux_sym_6612 (l := l)).le aux_decl_167 (z.trans_le aux_sym_4182).ne'))
    have := (PadicMatrixNs4.aux_decl_269 (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, aux_sym_4725, a1, a2⟩ := aux_lem_8628 (aux_lem_12045 le_rfl n1 (aux_sym_5336.trans_le norm_le_lem_312))
  rw [← Units.val_mul] at aux_sym_4725 a1
  rw [← Units.inv_eq_of_mul_eq_one_right aux_sym_4725] at a2
  have aux_sym_6964 : ∀ T ∈ ({W * aux_sym_6929.aux_sym_8265 l t * W⁻¹, (W * aux_sym_6929.aux_sym_8265 l t * W⁻¹)⁻¹} : Set _),
      ‖(aux_sym_6929.aux_sym_8265 l b * ν * g * T * (aux_sym_6929.aux_sym_8265 l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := aux_sym_2926 T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show aux_sym_6929.aux_sym_8265 l b * ν * g * T * (aux_sym_6929.aux_sym_8265 l b * ν * g)⁻¹ = aux_sym_6929.aux_sym_8265 l b * ν * (aux_sym_6929.aux_sym_8265 l b)⁻¹ * κ * (κ⁻¹ * aux_sym_6929.aux_sym_8265 l b * g * T *
      (κ⁻¹ * aux_sym_6929.aux_sym_8265 l b * g)⁻¹) * (aux_sym_6929.aux_sym_8265 l b * ν * (aux_sym_6929.aux_sym_8265 l b)⁻¹ * κ)⁻¹ by group]
    exact (aux_sym_10648 a2 _).trans ((aux_sym_1545 a1 _).trans this)
  have d1 := aux_lem_16410 aux_sym_3338 (aux_lem_28295 γ)
  refine ⟨mul_mem (mul_mem (mul_mem aux_sym_5581 aux_sym_576) aux_sym_626) (inv_mem (mul_mem aux_sym_5581 aux_sym_576)), fun z => t1 (conj_eq_one_iff.1 z),
    of_norm_lem_51 (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (aux_sym_6964 _ (.inl rfl))) ?_, ⟨_, aux_mem_lem_289 aux_sym_5581⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := aux_lem_16410 (aux_lem_16410 d1 dt) (aux_lem_26529 d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := aux_sym_6964 _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (mem_of_norm_lem_2 z ?_) (mem_of_norm_lem_2 z ((aux_sym_1545 e1 _).trans (n.trans (pow_le_pow_of_le_one aux_sym_6612.le aux_decl_167.le (by omega))))))
      ⟨mem_of_norm_lem_8 e1 (norm_le_lem_73 e1 aux_sym_6909.1.2.1) (norm_le_lem_73 e1 aux_sym_6909.1.2.2), (aux_iff_lem_1573 h).2 aux_sym_6909.2⟩
    rw [mul_sub, ← aux_iff_lem_389.1 (aux_mem_lem_289 aux_sym_5581).2 ε c, show (aux_sym_6929.aux_sym_8265 l b).1 * ε = _ from aux_sym_3657, mul_one, ← sub_one_mul]
    exact (aux_sym_10648 e1 _).trans aux_sym_5336.le
end aux_sym_6671.E7
