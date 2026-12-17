import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
set_option autoImplicit false

namespace aux_sym_9017.AuxNs572.AuxNs57
open IntermediateField Set AuxNs5267.aux_sym_2504.J aux_sym_10583 Submodule
variable {k Ω L S σ τ κ : Type} [Field k] [Field Ω] [Field L] [Field S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {O : ValuationSubring L} {φ : O →+* S}
def aux_sym_6687 (φ : O →+* S) (a : L) (b : S) : Prop := ∃ h, φ ⟨a, h⟩ = b
namespace aux_sym_6687
variable {a a' : L} {b b' : S}
theorem mul (p : aux_sym_6687 φ a b) (q : aux_sym_6687 φ a' b') : aux_sym_6687 φ (a * a') (b * b') := ⟨mul_mem p.1 q.1, (map_mul φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem add (p : aux_sym_6687 φ a b) (q : aux_sym_6687 φ a' b') : aux_sym_6687 φ (a + a') (b + b') := ⟨add_mem p.1 q.1, (map_add φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem pow (p : aux_sym_6687 φ a b) (n : ℕ) : aux_sym_6687 φ (a ^ n) (b ^ n) := ⟨pow_mem p.1 n, (map_pow φ ⟨a, p.1⟩ n).trans (congrArg (· ^ n) p.2)⟩
theorem aux_sym_121 (n : ℕ) : aux_sym_6687 φ n n := ⟨natCast_mem O n, map_natCast φ n⟩
theorem aux_sym_62 : aux_sym_6687 φ 1 1 := ⟨one_mem O, map_one φ⟩
theorem aux_decl_100 {ι : Type} [Fintype ι] {f : ι → L} {g : ι → S} (h : ∀ i, aux_sym_6687 φ (f i) (g i)) : aux_sym_6687 φ (∏ i, f i) (∏ i, g i) :=
  Finset.prod_hom_rel aux_sym_62 fun i _ _ => (h i).mul
theorem det {m : Matrix σ σ L} {m' : Matrix σ σ S} (h : ∀ i j, aux_sym_6687 φ (m i j) (m' i j)) : aux_sym_6687 φ m.det m'.det := by
  have e : O.subtype (Matrix.of fun i j => (⟨m i j, (h i j).1⟩ : O)).det = m.det := O.subtype.map_det _
  exact e ▸ ⟨Subtype.property _, (φ.map_det _).trans (congrArg _ (Matrix.ext fun i j => (h i j).2))⟩
variable [IsLocalHom φ]
theorem val (p : aux_sym_6687 φ a b) (n : b ≠ 0) : O.valuation a = 1 := (O.valuation_eq_one_iff ⟨a, p.1⟩).1 (.of_map φ _ (p.2.trans_ne n).isUnit)
theorem aux_decl_130 (p : aux_sym_6687 φ a b) (n : b ≠ 0) : aux_sym_6687 φ a⁻¹ b⁻¹ := by
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, p.val n, inv_one])
  have q := p.mul (⟨m, rfl⟩ : aux_sym_6687 φ a⁻¹ _)
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 ((p.val n).trans_ne one_ne_zero))] at q
  exact ⟨m, eq_inv_of_mul_eq_one_right (q.2.symm.trans (map_one φ))⟩
theorem aux_sym_3679 (p : aux_sym_6687 φ a b) (h : O.valuation (a' - a) < 1) : aux_sym_6687 φ a' b := by
  have m := (O.valuation_le_one_iff _).1 h.le
  simpa using add (⟨m, by_contra fun n => h.ne (val ⟨m, rfl⟩ n)⟩ : aux_sym_6687 φ (a' - a) 0) p
end aux_sym_6687

theorem aux_sym_7739 (e : κ ↪ σ) (m : Matrix σ σ S) (h : ∀ a, ∀ b ∉ range e, m a b = if a = b then 1 else 0) : m.det = (m.submatrix e e).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' m (· ∈ range e) fun i p j q => (h i j q).trans (ite_eq_right fun z : i = j => q (z ▸ p)),
    show Matrix.toSquareBlockProp m (fun i => ¬ i ∈ range e) = 1 from Matrix.ext fun a b => (h _ _ b.2).trans (if_congr Subtype.ext_iff.symm rfl rfl),
    Matrix.det_one, mul_one]
  let := Subtype.fintype (· ∈ range e)
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.2) (Matrix.toSquareBlockProp m (· ∈ range e))).symm
variable [Algebra Ω L] {D : κ → Derivation Ω L L}
theorem card_eq_lem_5 (μ : L) (ξ : κ → L) : aux_decl_357 (D ·) (fun o => μ * o.elim 1 ξ) = μ ^ (Fintype.card κ + 1) * aux_sym_7980 D ξ := by
  have e : aux_decl_357 (D ·) (·.elim 1 ξ) = aux_sym_7980 D ξ := aux_sym_7739 .some _ fun a b n => by
    cases b with
    | none => cases a <;> simp
    | some b => exact (n ⟨b, rfl⟩).elim
  rw [← e, ← Fintype.card_option, aux_decl_357, aux_decl_357, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 fun a => D a μ / μ) none rfl fun a b => ?_
  cases a with
  | none => simp
  | some a =>
    simp only [Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul]
    rw [← mul_assoc, div_mul_cancel_of_imp fun z => by rw [z, map_zero], mul_comm (D a μ)]
section
variable {m : ℕ} {g : L} {γ γ' : O.ValueGroup}
theorem aux_sym_43 (h : aux_sym_6738 D O m g γ) (a : L) (l : O.valuation a * γ ≤ γ') : aux_sym_6738 D O m (a * g) γ' := h.imp fun _ u => ⟨u.1, (map_mul _ _ _).trans_le
  ((mul_le_mul_right u.2 _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left l _)))⟩
theorem aux_sym_4688 (h : aux_sym_6738 D O m g γ) {a : L} (l : a ∈ O) : aux_sym_6738 D O m (a * g) γ := aux_sym_43 h a (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 l))
theorem aux_sym_4680 (h : aux_sym_6738 D O m g γ) (o : Over Ω O) : ∀ g' ∈ span Ω {g}, aux_sym_6738 D O m g' γ := fun _ p =>
  (mem_span_singleton.1 p).elim fun c e => e ▸ (Algebra.smul_def c g).symm ▸ aux_sym_4688 h (o c)
theorem aux_sym_7737 {D' : κ → Derivation Ω L L} {J : L} (c : ∀ v, aux_sym_7980 D' v = J * aux_sym_7980 D v) : aux_sym_6738 D' O m g γ ↔ aux_sym_6738 D O m g (γ * O.valuation J ^ m) :=
  exists_congr fun v => and_congr_right fun _ => by rw [c, map_mul, mul_pow, mul_assoc]
variable [CharZero Ω] (aux_sym_9394 : cardDef_144) {y : κ → L} (f : AuxStruct153 y D) (d : aux_sym_10287 Ω O)
include aux_sym_9394 f d
theorem card_of_option_lem_2 {x : Option κ → L} (h : ∀ o, aux_sym_6738 D O m (x o) γ) : aux_sym_6738 D O ((Fintype.card κ + 1) * m + 1) (aux_decl_357 (D ·) x) (γ ^ (Fintype.card κ + 1)) := by
  obtain ⟨o, aux_sym_4537⟩ := Finite.exists_max fun o => O.valuation (x o)
  have e : x ∘ Equiv.swap none o = fun b => x o * b.elim 1 fun a => x (Equiv.swap none o (some a)) / x o := funext fun b => by
    cases b with
    | none => simp
    | some a => exact (mul_div_cancel_of_imp' fun z => (Valuation.zero_iff _).1 (le_zero_iff.1 ((aux_sym_4537 _).trans_eq (by rw [z, map_zero])))).symm
  have q : aux_decl_357 (D ·) x = (Equiv.Perm.sign (Equiv.swap none o) : ℤ) * aux_decl_357 (D ·) (x ∘ Equiv.swap none o) :=
    (congrArg Matrix.det (Matrix.ext fun a b => by simp)).trans (Matrix.det_permute' (Equiv.swap none o) _)
  rw [q, e, card_eq_lem_5, ← mul_one (γ ^ _)]
  refine aux_sym_4688 (((aux_sym_9394 Ω L f.fg κ y D f O d).2.2 _ _ _ ((h o).imp fun _ u => ⟨u.1, ?_⟩)).2.1 1 _ 1 ⟨_, fun a => (O.valuation_le_one_iff _).1
    ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (aux_sym_4537 _) zero_le)), by rw [one_mul, pow_one]⟩) (intCast_mem O _)
  rw [map_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left' u.2 _
omit [Fintype κ] aux_sym_9394 d in
theorem aux_sym_98 : FiniteDimensional (adjoin Ω (range y)) L ∧ Algebra.IsSeparable (adjoin Ω (range y)) L := by
  have := f.tb.isAlgebraic_field
  have := fg_top_iff.1 f.fg
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) L
  exact ⟨Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
theorem aux_sym_308 {i : κ} (v : aux_sym_2744 Ω O y i) (u : AuxNs2909 O (y i)) (h : aux_sym_6738 D O 1 g (O.valuation (y i)⁻¹)) : y i * g ∈ O := by
  rw [(aux_sym_9394 Ω L f.fg κ y D f O d).2.1 y i _ _ _ v u, show aux_sym_7980 D y = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_inv₀,
    le_inv_mul_iff₀ ((Valuation.pos_iff _).2 u.1), map_one, one_pow, ← map_mul] at h
  exact (O.valuation_le_one_iff _).1 h
end

theorem aux_sym_299 {ι : Type} [Algebra k L] (N : Set L) (N' : Submodule k L) (gen : ∀ A ∈ N, ∀ ξ : κ → L, (∀ o : Option κ, (A * ∏ a, ξ a) * o.elim 1 ξ ∈ N) → A * aux_sym_7980 D ξ ∈ N')
    {x : ι → L} {ρ : L} {c : ℕ} (h : ∀ g ∈ aux_sym_251 k x ^ (c + Fintype.card κ + 1), ρ * g ∈ N) : ∀ g ∈ aux_sym_9497 k (D ·) x * aux_sym_251 k x ^ c, ρ * g ∈ N' := by
  refine (mul_le (P := N'.comap (LinearMap.mulLeft k ρ))).2 fun a p b q =>
    (span_le (p := (N'.comap (LinearMap.mulLeft k ρ)).comap (LinearMap.mulRight k b))).2 (range_subset_iff.2 fun I => ?_) p
  show ρ * (aux_decl_357 (D ·) (x ∘ I) * b) ∈ N'
  have mm : ∀ (J : κ → ι) o, ρ * (b * (∏ a, x (J a)) * x o) ∈ N := fun J o => h _ (by
    rw [pow_succ, pow_add, ← Finset.card_univ, ← Finset.prod_const]
    exact mul_mem_mul (mul_mem_mul q (Finset.prod_hom_rel (r := fun a (U : Submodule k L) => a ∈ U) (one_le.1 le_rfl)
      fun a _ _ => mul_mem_mul (subset_span ⟨J a, rfl⟩))) (subset_span ⟨o, rfl⟩))
  by_cases z : x (I none) = 0
  · rw [show aux_decl_357 (D ·) (x ∘ I) = 0 from Matrix.det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [z], zero_mul, mul_zero]
    exact zero_mem _
  obtain ⟨ξ, e⟩ : ∃ ξ : κ → L, ∀ o, x (I o) = x (I none) * o.elim 1 ξ :=
    ⟨fun a => x (I (some a)) / x (I none), Option.forall.2 ⟨(mul_one _).symm, fun a => (mul_div_cancel₀ _ z).symm⟩⟩
  rw [show x ∘ I = _ from funext e, card_eq_lem_5]
  convert gen _ (mm (fun _ => I none) (I none)) ξ fun o => ?_ using 1
  · rw [Finset.prod_const, Finset.card_univ]
    ring
  · convert mm (fun a => I (some a)) (I o) using 1
    rw [e o, Finset.prod_congr rfl fun a _ => e (some a), Finset.prod_mul_distrib]
    simp only [Option.elim_some]
    ring

variable [Algebra k L] [Algebra k S]
theorem aux_sym_4418 (c : ∀ c : k, aux_sym_6687 φ (algebraMap k L c) (algebraMap k S c)) {M : Submodule k L} (f : M.FG) {π : L} (h : ∀ g ∈ M, π * g ∈ O) :
    ∃ N : Submodule k S, N.FG ∧ ∀ b, b ∈ N ↔ ∃ g ∈ M, aux_sym_6687 φ (π * g) b := by
  have := Module.Finite.iff_fg.2 f
  let ψ : M →ₗ[k] S := ⟨⟨fun g => φ ⟨_, h g g.2⟩, fun a b => (congrArg φ (Subtype.ext (mul_add π _ _))).trans (map_add φ _ _)⟩, fun a g =>
    (congrArg φ (Subtype.ext ((mul_smul_comm a π g.1).trans (Algebra.smul_def _ _)))).trans (((c a).mul ⟨h g g.2, rfl⟩).2.trans (Algebra.smul_def _ _).symm)⟩
  exact ⟨LinearMap.range ψ, Module.Finite.iff_fg.1 inferInstance, fun b => ⟨fun ⟨g, e⟩ => ⟨g, g.2, _, e⟩, fun ⟨g, m, _, e⟩ => ⟨⟨g, m⟩, e⟩⟩⟩
variable (k φ) in
def auxDef_12227 (i : σ) : Prop := ∀ (u : σ → L) E (w : {j // j ≠ i} → S) Δ, AuxStruct153 (k := k) u E → aux_sym_2744 k O u i → AuxNs2909 O (u i) → (∀ j, aux_sym_6687 φ (u j.1) (w j)) → AuxStruct153 (k := k) w Δ →
  ∀ g η A h r, aux_sym_6687 φ g (A * ∏ j, h j) → aux_sym_6687 φ (u i * η) (A ^ (r + 1) * (∏ j, h j) ^ r * aux_sym_7980 Δ h) → ∃ m, aux_sym_6687 φ (u i * m) (A * aux_sym_7980 Δ h) ∧
    ∀ U, aux_sym_10287 k U → ∀ a, ∀ β ≠ (0 : L), aux_sym_6738 E U a g (U.valuation β) → aux_sym_6738 E U ((r + 1) * a + 1) η (U.valuation β ^ (r + 1)) → aux_sym_6738 E U (a + 1) m (U.valuation β)

theorem aux_sym_10407 [CharZero k] [Algebra k Ω] [IsScalarTower k Ω L] (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9394 : cardDef_144) (rel : auxDef_3761) (log : auxDef_13449) {t : τ → Ω} {y : κ → L} {i : τ}
    {s : {j // j ≠ i} → S} {y' : κ → S} {Δ : κ → Derivation (adjoin k (range s)) S S} (aux_sym_3140 : auxDef_12227 k φ (.inl i : τ ⊕ κ)) (fg : AuxNs15 k L)
    (aux_sym_3308 : aux_sym_2744 k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (aux_sym_6786 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, aux_sym_6687 φ (algebraMap k L c) (algebraMap k S c))
    (hs : ∀ j, aux_sym_6687 φ (algebraMap Ω L (t j.1)) (s j)) (hy : ∀ j, aux_sym_6687 φ (y j) (y' j)) (f : AuxStruct153 y D) (f' : AuxStruct153 y' Δ) {γ : ∀ U : ValuationSubring L, U.ValueGroup}
    (h_step_18614 : ∀ U, γ U ≠ 0) {ι : Type} {x : ι → S} {ρ : S} {w c : ℕ} (h : ∀ b ∈ aux_sym_251 k x ^ (c + Fintype.card κ + 1), ρ * b ∈ φ '' {g | AuxStruct77 D w γ g.1}) :
    ∀ b ∈ aux_sym_9497 k (Δ ·) x * aux_sym_251 k x ^ c, ρ * b ∈ φ '' {g | AuxStruct77 D (w + 1) γ g.1} := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have aux_sym_7136 : ∀ U : ValuationSubring L, aux_sym_10287 Ω U → Over k U := fun U d c => IsScalarTower.algebraMap_apply k Ω L c ▸ d.2 _
  refine aux_sym_299 _ ⟨⟨⟨φ '' {g | AuxStruct77 D (w + 1) γ g.1}, ?_⟩, 0, fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩ ?_ h
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((aux_sym_9394 Ω L f.fg κ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    exact ⟨⟨_, (cs a).1⟩ * b, fun U d => aux_sym_4688 (q U d) (aux_sym_7136 U d a), by rw [map_mul, (cs a).2, Algebra.smul_def]⟩
  rintro _ ⟨g₁, G₁, rfl⟩ ξ H
  choose g G hg using H
  generalize hz : Sum.elim (algebraMap Ω L ∘ t) y = z at aux_sym_3308
  have aux_sym_7014 : ∀ j, z (.inl j) = algebraMap Ω L (t j) := fun _ => hz ▸ rfl
  obtain ⟨-, aux_sym_7654, ⟨π, un⟩, up, -, aux_sym_4713⟩ := aux_sym_1466 k L fg _ O z _ aux_sym_3308
  obtain ⟨D₀, f₀⟩ := (aux_sym_7649 k L fg _ z aux_sym_3308.1).1.exists
  obtain ⟨E, aux_sym_9634⟩ := (aux_sym_7649 k L fg _ _ (up π un).1).1.exists
  obtain ⟨aux_sym_9461, aux_sym_4629⟩ := (aux_sym_7649 k L fg _ z aux_sym_3308.1).2 _ E aux_sym_9634
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : {j : τ ⊕ κ // j ≠ .inl i} → S, ∀ j, aux_sym_6687 φ (z j.1) (v j) := ⟨_, fun j => ⟨aux_sym_7654 j.1, rfl⟩⟩
  obtain ⟨aux_sym_5059, tb⟩ := aux_sym_4713 S φ v aux_sym_6786 lo cs aux_sym_6589
  obtain ⟨Γ, h_step_43865⟩ := (aux_sym_7649 k S aux_sym_5059 _ v tb).1.exists
  obtain ⟨⟨e, e0, ε⟩, aux_sym_6360⟩ := log k L fg _ z D₀ f₀ O _ π E aux_sym_3308 un aux_sym_9634
  obtain ⟨r1, r2⟩ := rel k Ω L _ κ z D₀ D .inr f₀ (hz ▸ f) (Sum.forall.2 ⟨fun j _ => ⟨_, (aux_sym_7014 j).symm⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  let n : κ ↪ {j : τ ⊕ κ // j ≠ .inl i} := ⟨fun a => ⟨.inr a, Sum.inr_ne_inl⟩, fun _ _ q => Sum.inr_injective (congrArg Subtype.val q)⟩
  have aux_sym_741 : ∀ P : {j : τ ⊕ κ // j ≠ .inl i} → Prop, (∀ j q, P ⟨.inl j, q⟩) → ∀ j ∉ range n, P j := fun P p =>
    Subtype.forall.2 (Sum.forall.2 ⟨fun j q _ => p j q, fun a _ q => (q ⟨a, rfl⟩).elim⟩)
  have aux_sym_3417 : v ∘ n = y' := funext fun a => by
    subst hz
    exact (aux_sym_6589 (n a)).2.symm.trans (hy a).2
  have aux_sym_1252 := (rel k _ S _ κ v Γ Δ n h_step_43865 (aux_sym_3417 ▸ f') (aux_sym_741 _ fun j q => ⟨⟨_, subset_adjoin k _ ⟨⟨j, fun p => q (congrArg _ p)⟩, rfl⟩⟩, by
    subst hz
    exact (hs _).2.symm.trans (aux_sym_6589 ⟨.inl j, q⟩).2⟩)).1
  have aux_sym_4220 : aux_sym_6687 φ (aux_decl_357 (D ·) fun o => (g o).1) ((φ g₁ * ∏ a, ξ a) ^ (Fintype.card κ + 1) * aux_sym_7980 Δ ξ) := card_eq_lem_5 (D := Δ) _ ξ ▸ aux_sym_6687.det
    (Option.forall.2 ⟨fun o => ⟨_, hg o⟩, fun a o => show aux_sym_6687 φ (D a (g o).1) (Δ a _) from r1 a (g o).1 ▸ (aux_sym_6360 S φ v Γ lo cs aux_sym_6589 h_step_43865 (n a) (g o)).imp fun _ q =>
      q.trans ((aux_sym_1252 a _).trans (congrArg _ (hg o)))⟩)
  obtain ⟨T, T', b, hT, aux_sym_8407, aux_sym_6691⟩ : ∃ (T : Ω) (T' : S) (b : _ → S), aux_sym_6687 φ (algebraMap Ω L T) T' ∧ ∏ j, b j = T' * ∏ a, ξ a ∧ aux_sym_7980 Γ b = aux_sym_7980 Δ ξ := by
    refine ⟨∏ j : {j : τ ⊕ κ // j ≠ .inl i}, Sum.elim t (fun _ => 1) j.1, _, fun j => Sum.elim (fun _ => v j) (fun _ => (1 : S)) j.1 * Sum.elim (fun _ => (1 : S)) ξ j.1,
      ?_, Finset.prod_mul_distrib.trans (congrArg _
      (Fintype.prod_of_injective n n.2 _ _ (aux_sym_741 _ fun _ _ => rfl) fun _ => rfl).symm), (aux_sym_7739 n _ fun a => aux_sym_741 _ fun j q => ?_).trans
        (congrArg _ (Matrix.ext fun a a' => (aux_sym_1252 a _).trans (congrArg _ (one_mul _))))⟩
    · rw [map_prod]
      exact aux_sym_6687.aux_decl_100 (Subtype.forall.2 (Sum.forall.2 ⟨fun j q => show aux_sym_6687 φ (algebraMap Ω L (t j)) _ from aux_sym_7014 j ▸ aux_sym_6589 ⟨.inl j, q⟩,
        fun a _ => show aux_sym_6687 φ (algebraMap Ω L 1) 1 from (map_one (algebraMap Ω L)).symm ▸ aux_sym_6687.aux_sym_62⟩))
    · exact (congrArg (Γ a) (mul_one _)).trans (h_step_43865.dual a _)
  have aux_sym_5370 : (e : S) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have re := (aux_sym_6687.aux_sym_121 (φ := φ) e).aux_sym_3679 ε
  have t0 := aux_sym_3308.1.1.ne_zero (.inl i)
  rw [aux_sym_7014] at re t0
  have h_step_40432 := Function.update_self (β := fun _ => L) (.inl i) π z
  obtain ⟨m, hm, am⟩ := aux_sym_3140 _ E v Γ aux_sym_9634 (up π un) (h_step_40432.symm ▸ un) (fun j => (Function.update_of_ne j.2 π z).symm ▸ aux_sym_6589 j) h_step_43865 (algebraMap Ω L T * (g none).1)
    (aux_sym_7980 E z * algebraMap Ω L ((e : Ω)⁻¹ * T ^ (Fintype.card κ + 1) / t i) * ((aux_decl_357 (D ·) fun o => (g o).1) * g₁.1)) (φ g₁) b (Fintype.card κ + 1)
    (by
      convert hT.mul ⟨_, hg none⟩ using 1
      rw [aux_sym_8407, Option.elim_none]
      ring) (by
      convert (((aux_sym_6687.aux_sym_121 e).aux_decl_130 aux_sym_5370).mul re).mul ((hT.pow (Fintype.card κ + 1)).mul (aux_sym_4220.mul ⟨g₁.2, rfl⟩)) using 1
      · rw [h_step_40432, map_div₀, map_mul, map_inv₀, map_natCast, map_pow]
        ring
      · rw [aux_sym_8407, aux_sym_6691, inv_mul_cancel₀ aux_sym_5370]
        ring)
  rw [h_step_40432, aux_sym_6691] at hm
  have q : aux_sym_6687 φ ((aux_sym_7980 E z)⁻¹ * algebraMap Ω L (e * t i) * m) (φ g₁ * aux_sym_7980 Δ ξ) := by
    convert ((aux_sym_6687.aux_sym_121 e).mul (re.aux_decl_130 aux_sym_5370)).mul hm using 1
    · rw [map_mul, map_natCast]
      have := un.1
      field_simp
    · rw [mul_inv_cancel₀ aux_sym_5370, one_mul]
  refine ⟨⟨_, q.1⟩, fun U d => ?_, q.2⟩
  obtain ⟨β, hβ⟩ := U.valuation_surjective (γ U)
  have aux_sym_3336 := (Valuation.ne_zero_iff U.valuation).2 aux_sym_9461
  have l : ∀ a, U.valuation (algebraMap Ω L a) ≤ 1 := fun a => (U.valuation_le_one_iff _).2 (d.2 a)
  have eβ : U.valuation (β / aux_sym_7980 E z ^ w) * U.valuation (aux_sym_7980 E z) ^ w = γ U := by rw [map_div₀, map_pow, hβ, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_3336)]
  have A := am U ⟨d.1, aux_sym_7136 U d⟩ w (β / aux_sym_7980 E z ^ w) (div_ne_zero ((Valuation.ne_zero_iff _).1 (hβ.trans_ne (h_step_18614 U))) (pow_ne_zero _ aux_sym_9461))
  rw [aux_sym_7737 (aux_sym_4629 D₀ f₀), aux_sym_7737 (aux_sym_4629 D₀ f₀), aux_sym_7737 (aux_sym_4629 D₀ f₀), r2 U d, r2 U d, r2 U d, pow_succ _ w, pow_succ _ (_ * w), pow_mul', ← mul_assoc (U.valuation _ ^ _), ← mul_assoc (U.valuation _), ← mul_pow, eβ,
    Nat.succ_mul, add_right_comm] at A
  refine aux_sym_43 (A (aux_sym_4688 (G none U d) (d.2 T)) (aux_sym_43 (((aux_sym_9394 Ω L f.fg κ y D f U d).2.2 _ _ _ (card_of_option_lem_2 aux_sym_9394 f d fun o => G o U d)).2.1 _ _ _ (G₁ U d)) _ ?_)) _ ?_
  · rw [← pow_succ, mul_comm, map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' (l _)) _
  · rw [map_mul, map_inv₀, mul_right_comm, mul_comm (γ U), inv_mul_cancel_left₀ aux_sym_3336]
    exact mul_le_of_le_one_right' (l _)

end aux_sym_9017.AuxNs572.AuxNs57
