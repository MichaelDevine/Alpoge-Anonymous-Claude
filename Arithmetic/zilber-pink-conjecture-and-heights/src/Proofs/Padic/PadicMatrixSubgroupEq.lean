import Proofs.Padic.PadicPolyMatrixNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix AuxStruct54
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
theorem aux_eq_lem_16028 {G : Type} [Group G] {t x : G} (c : Commute x t) (g A B : G) :
    B * (((t * g)⁻¹ * (A * B))⁻¹ * (g⁻¹ * x * g) * ((t * g)⁻¹ * (A * B))) * B⁻¹ = A⁻¹ * x * A := by
  conv_rhs => rw [← c.symm.mul_inv_cancel]
  group
theorem aux_eq_lem_2395 {G : Type} [Group G] {t x : G} (c : Commute x t) (g s y : G) :
    g⁻¹ * (s * x) * g * (g⁻¹ * (t * y) * g) = g⁻¹ * (s * t * (x * y)) * g := by
  rw [mul_assoc s t, ← mul_assoc t, ← c.eq]; group
theorem aux_lem_11228 {ι β : Type} {A : Set ι} {S : Set β} (R : ι → β → Prop) (h : ∀ i ∈ A, ∃ η ∈ S, R i η)
    (u : ∀ i ∈ A, ∀ j ∈ A, ∀ η, R i η → R j η → i = j) : A.encard ≤ S.encard := by
  choose f a b using h
  exact Function.Embedding.encard_le ⟨fun i => ⟨f i i.2, a _ _⟩, fun i j e => Subtype.ext (u _ i.2 _ j.2 _ (b _ _) 
    ((show f i i.2 = f j j.2 from congrArg Subtype.val e) ▸ b j j.2))⟩
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [hp : Fact p.Prime] (e : aux_sym_6649 D C p)
def aux_sym_4529 (γ θ η : U D.n p) : Prop := η.1 ∈ e.aux_sym_6952 ∧ Commute η γ ∧ Commute η θ
structure AuxStruct249 (P : aux_sym_3628 e) (γ θ g : U D.n p) (N N₁ : ℕ) : Prop where
  bs : ∃ b, AuxStruct50 P b γ.1
  aux_sym_5344 : θ.1 ∈ aux_sym_2902 D p ∧ aux_sym_22 P (P.aux_decl_212 θ.1) ∧ Commute γ θ
  hg : aux_sym_10576 D.L g.1 ∧ aux_sym_574 N₁ g ∧ (∀ q, aux_sym_2031 q 1 (g⁻¹ * γ * g).1) ∧ aux_sym_574 N (g⁻¹ * θ * g)
def aux_sym_10149 (c : ℕ) : Prop := ∀ P γ θ g N N₁ (T : Subgroup (U D.n p)), AuxStruct249 e P γ θ g N N₁ →
  (∀ t ∈ T, aux_sym_10576 D.L t.1 ∧ aux_sym_574 N₁ t ∧ ∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
theorem aux_lem_16321 {k : U D.n p} (h : k.1 ∈ aux_sym_8795 D p 3) : aux_sym_574 1 k := aux_sym_5111.2 fun q => coe_units_inv k ▸ aux_lem_12701 h q
omit hp in
theorem aux_sym_4293 (grp : auxDef_14198) (red : auxDef_12687) (rat : auxDef_4220) (aux_sym_6291 : finsetCardDef_72) (aux_sym_922 : auxDef_11029) (gen : primeFinsetDef_5) : primeDef_117 fun e c => aux_sym_10149 e c := fun D C g₀ aux_sym_10991 => by
  obtain ⟨N₀, 𝒮, n0, gen⟩ := gen D
  obtain ⟨c1, -, grp⟩ := grp D C g₀ aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g₀ aux_sym_10991
  obtain ⟨aux_sym_10146, -, rat⟩ := rat D C g₀ aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_6291⟩ := aux_sym_6291 (N₀ * 1 * N₀) D C g₀ aux_sym_10991
  obtain ⟨aux_sym_4544, -, aux_sym_922⟩ := aux_sym_922 D C g₀ aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + 2 * aux_sym_10046 + aux_sym_4544 + 𝒮.card + 3 * N₀ ^ 4 + 3 * N₀ ^ 2 + 3, by omega,
    fun p hp e eg hc P γ θ g N N₁ T ⟨⟨b, bs⟩, aux_sym_5344, hg⟩ hT ι s t ht l => by_contra fun no => ?_⟩
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp p e eg (by omega)
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => ((red p e eg (by omega)).2.1 P Q).2
  have h_step_45792 := of_prime_lem_153 hp.out hg.2.1 (aux_lem_16321 bs.2.2.2.1) hg.2.2.1
  have h_step_15460 : aux_sym_4529 e γ θ γ := ⟨aux_mem_lem_2506 bs.2.2.2.1, .refl _, aux_sym_5344.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | aux_sym_4529 e γ θ η ∧ aux_sym_22 P (P.aux_decl_212 η.1) ∧ ∃ t ∈ T, aux_sym_574 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (aux_eq_lem_12382 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').aux_decl_157 (aux_eq_lem_2395 ((hT _ c').2.2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (aux_eq_lem_9541 (P := P)).symm ▸ (r2 _ _ aux_sym_5344.2.1).2.1 _ (.inl (r2 _ _ aux_sym_5344.2.1).1), 1, T.one_mem,
        (h_step_45792.pow 0).aux_decl_157 (by group)⟩ }
  have hS := aux_sym_922 p e eg (by omega) P b γ (S.map (Units.coeHom _)) (N₁ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).2.1.aux_decl_130.mul ((hg.2.1.mul d).mul hg.2.1.aux_decl_130)).aux_decl_157 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have : ∀ i ∈ s, ∃ B ∈ 𝒮, ∃ A : U D.n p, A.1 ∈ aux_sym_2902 D p ∧ ∀ B' : (aux_sym_5046 D.n ℚ)ˣ, B'.1 = B → aux_sym_574 1 ((t i * g)⁻¹ * (A * aux_sym_7971 p B')) := fun i m => by
    obtain ⟨B, a, d, α, k, h⟩ := gen p _ (t i * g).1 hp.out ⟨Units.isUnit _, (hT _ (ht i m)).1.mul hg.1⟩ ((hT _ (ht i m)).2.1.mul hg.2.1)
    refine ⟨B, a, ⟨_, _, K.aux_eq_lem_12394 k, K.aux_eq_lem_12667 k⟩, K.aux_mem_lem_2260 k, ?_⟩
    rintro B rfl
    rwa [← coe_units_inv, aux_eq_lem_7517] at h
  choose! f f1 A a1 a2 using this
  have := aux_sym_6671.aux_sym_8015.aux_lem_150 s (fun i j => ∃ η ∈ S, aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g))
    (B := 𝒮.card * (3 * N₀ ^ 2 * (N₀ * N * N₀) * p) ^ aux_sym_10046) (fun s' aux_sym_9323 l => ?_) fun j _ =>
    ⟨(aux_lem_11228 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.aux_decl_130).aux_decl_157 (by group))).trans hS,
      (aux_lem_11228 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.aux_decl_130.mul d).aux_decl_157 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have aux_sym_9368 : 3 * N₀ ^ 2 * (N₀ * N * N₀) * p ≤ N * p * (N * p) := by
      rw [show 3 * N₀ ^ 2 * (N₀ * N * N₀) * p = 3 * N₀ ^ 4 * (N * p) by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have aux_sym_9616 : 2 * p ^ aux_sym_4544 + 1 ≤ N * p * (N * p) ^ aux_sym_4544 := (show _ ≤ 3 * p ^ aux_sym_4544 by have := pow_pos hp.out.pos aux_sym_4544; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    refine l.not_ge (this.trans ((Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N * p by omega) (Nat.pow_le_pow_left aux_sym_9368 _)) aux_sym_9616).trans ?_))
    generalize N * p = X at *
    exact (show _ = X ^ (2 * aux_sym_10046 + aux_sym_4544 + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B, m, l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun i m => f1 i (aux_sym_9323 m)) l
  obtain ⟨B, rfl⟩ := aux_sym_10647.aux_sym_303 (n0 B m)
  have h_step_10505 := aux_lem_11155 (p := p) (n0 _ m)
  have k := fun i (m : i ∈ s'.filter (f · = B.1)) => a2 i (aux_sym_9323 (Finset.mem_filter.1 m).1) B (Finset.mem_filter.1 m).2.symm
  have aux_sym_6521 := fun i (m : i ∈ s'.filter (f · = B.1)) => ht i (aux_sym_9323 (Finset.mem_filter.1 m).1)
  have key : ∀ i ∈ s'.filter (f · = B.1), ∀ x M, Commute x (t i) → aux_sym_574 M (g⁻¹ * x * g) → AuxNs3969 (N₀ * M * N₀) ((A i).1⁻¹ * x.1 * (A i).1) :=
    fun i m x M c d => coe_units_inv (A i) ▸ ((h_step_10505.mul (((k i m).aux_decl_130.mul d).mul (k i m))).mul h_step_10505.aux_decl_130).aux_decl_157 (aux_eq_lem_16028 c _ _ _)
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, κ, h_step_42506, h⟩ := aux_sym_6291 p e eg (by omega) _ _ γ θ ι _ (fun _ => P) (fun i => (A i).1)
    ⟨mul_pos three_pos (pow_pos h_step_10505.1 2), dvd_mul_right _ _, (Nat.coprime_of_lt_prime (mul_pos three_pos (pow_pos h_step_10505.1 2)).ne' (by omega) hp.out).symm⟩
    l aux_sym_5344.1 fun i m => ⟨(rat p e eg (by omega) P b γ bs).1, aux_sym_5344.2.1, a1 i (aux_sym_9323 (Finset.mem_filter.1 m).1), fun n =>
      key i m (γ ^ n) 1 (((hT _ (aux_sym_6521 i m)).2.2 _ (.inr h_step_15460)).pow_left n) ((h_step_45792.pow n).aux_decl_157 (aux_lem_67 _ _ _)),
      key i m θ N ((hT _ (aux_sym_6521 i m)).2.2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, h_step_17749, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ h_step_42506
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h h_step_17749
  have c : ∀ x : U D.n p, x.1 ∈ aux_sym_8795 D p (3 * N₀ ^ 2) → ∀ q, aux_sym_2031 q 1 ((aux_sym_7971 p B)⁻¹ * x * aux_sym_7971 p B).1 := fun x m =>
    aux_lem_1182 h_step_10505 (aux_sym_2605.2 fun q => (aux_sym_2605.1 m.2.1 q).mono (aux_sym_7175 q (dvd_mul_left _ _)))
  have d : aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * (A i * κ * (A j)⁻¹) * t j) * g) := (((k i aux_sym_3).mul (aux_sym_5111.2 fun q => ⟨c κ h_step_42506 q,
    (by group : (aux_sym_7971 p B)⁻¹ * κ⁻¹ * aux_sym_7971 p B = ((aux_sym_7971 p B)⁻¹ * κ * aux_sym_7971 p B)⁻¹) ▸ c _ h_step_17749 q⟩)).mul (k j aux_sym_4182).aux_decl_130).aux_decl_157 (by group)
  have z : aux_sym_4529 e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, (Finset.mem_filter.1 aux_sym_3).1, j, (Finset.mem_filter.1 aux_sym_4182).1, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _,
    T.mul_mem (T.inv_mem (aux_sym_6521 i aux_sym_3)) (aux_sym_6521 j aux_sym_4182), d.aux_decl_157 (by rw [mul_assoc (t i)⁻¹, ((hT _ (aux_sym_6521 j aux_sym_4182)).2.2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

omit hp
variable {n : ℕ} {x y : U n p} {q : auxDef_9580 p}
def ev (q : auxDef_9580 p) : U n p →* (aux_sym_5046 n ℚ_[q.1.1])ˣ := aux_sym_255 (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q)
theorem aux_eq_lem_16118 (h : ev q x = ev q y) (i j) : x.1 i j q = y.1 i j q := congrArg (·.1 i j) h
theorem aux_lem_33449 {N : ℕ} (h : ev q x = ev q y) (c : aux_sym_2031 q 1 ((N : aux_sym_1633 p) • x.1)) : aux_sym_2031 q 1 ((N : aux_sym_1633 p) • y.1) := fun i j =>
  (congrArg (‖(N : ℚ_[q.1.1]) * ·‖) (aux_eq_lem_16118 h i j)).symm.trans_le (c i j)
theorem aux_eq_lem_4159 {κ κ' : Type} {a b : Matrix κ κ' (aux_sym_1633 p)} (h : ∀ q, a.map (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q) =
    b.map (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q)) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem aux_sym_229 (f : ∀ q : auxDef_9580 p, (aux_sym_5046 n ℚ_[q.1.1])ˣ) : ∃ t : U n p, ∀ q, ev q t = f q :=
  have : (of fun i j q => (f q).1 i j : aux_sym_5046 n (aux_sym_1633 p)) * (of fun i j q => (f q)⁻¹.1 i j : aux_sym_5046 n (aux_sym_1633 p)) = 1 := aux_eq_lem_4159 fun q =>
    Matrix.map_mul.trans ((f q).mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
theorem aux_lem_7250 {Λ : MatrixSumStruct n} (h : ∀ q, aux_sym_10576 Λ (ev q x).1) : aux_sym_10576 Λ x.1 := R.aux_iff_lem_423.2 (aux_eq_lem_4159 fun q => by
  rw [Matrix.map_mul, Matrix.map_mul]; exact R.aux_iff_lem_423.1 (h q))
theorem aux_lem_16006 {N F : ℕ} {s : aux_sym_5046 n ℚ} (a : ¬ q.1.1 ∣ F) (h : ∃ A, aux_sym_3395 A = (N : ℚ) • (F : ℚ) • s) : aux_sym_2031 q 1 ((N : aux_sym_1633 p) • aux_sym_4055 p s) := by
  have := aux_lem_9509 (q := q) h
  rwa [aux_eq_lem_9471, smul_comm, ← mul_one (1 : ℝ), ← congrArg (· * 1) (Padic.norm_natCast_eq_one_iff.2 ((q.1.2.coprime_iff_not_dvd).2 a)),
    aux_sym_8780 (Nat.pos_of_ne_zero fun e : F = 0 => a (e ▸ dvd_zero _))] at this
include hp
variable {e} {P : aux_sym_3628 e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : aux_sym_10149 e c) (hw : aux_sym_10576 D.L w.1) (aux_sym_1254 : aux_sym_574 1 w)
include h hw aux_sym_1254
theorem aux_sym_10088 (d : AuxStruct249 e P γ θ g N N₁) (𝒪 : Submonoid (aux_sym_5046 D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, aux_sym_3395 A = (N₁ : ℚ) • o) {ι : Type} (s : Finset ι)
    (x : ι → (aux_sym_5046 D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, aux_sym_10576 D.L (x i).1 ∧ (∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute (w⁻¹ * η * w) (aux_sym_7971 p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F i * F j → aux_sym_2031 q 1 (g⁻¹ * (w * aux_sym_7971 p ((x i)⁻¹ * x j) * w⁻¹) * g).1 ∧
        aux_sym_2031 q 1 (g⁻¹ * (w * aux_sym_7971 p ((x j)⁻¹ * x i) * w⁻¹) * g).1 := by
  classical
  let φ := (MulAut.conj w).toMonoidHom.comp (aux_sym_7971 p)
  let T : auxDef_9580 p → Subgroup (aux_sym_5046 D.n ℚ)ˣ := fun q =>
    { carrier := {s | aux_sym_10576 D.L s.1 ∧ (∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute (w⁻¹ * η * w) (aux_sym_7971 p s)) ∧
        ∃ F : ℕ, ¬ q.1.1 ∣ F ∧ (F : ℚ) • s.1 ∈ 𝒪 ∧ (F : ℚ) • s⁻¹.1 ∈ 𝒪}
      mul_mem' := fun ⟨a, b, F, c, d⟩ ⟨a', b', F', c', d'⟩ => ⟨a.mul a', fun η m => map_mul (aux_sym_7971 p) _ _ ▸ (b η m).mul_right (b' η m),
        F * F', q.1.2.not_dvd_mul c c', by rw [Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d.1 d'.1, by
          rw [_root_.mul_inv_rev, mul_comm F, Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d'.2 d.2⟩
      one_mem' := ⟨fun _ => by simp, fun η m => map_one (aux_sym_7971 p) ▸ .one_right _, 1, q.1.2.not_dvd_one, by simp [one_mem]⟩
      inv_mem' := fun ⟨a, b, F, c, d⟩ => ⟨a.aux_decl_130 (Units.mul_inv _), fun η m => map_inv (aux_sym_7971 p) _ ▸ (b η m).inv_right, F, c, d.symm⟩ }
  choose t ht using fun i => aux_sym_229 fun q : auxDef_9580 p => ev q (φ (if q.1.1 ∣ F i then 1 else x i))
  have k : ∀ q, ∀ s ∈ T q, ∀ t, ev q (φ s) = ev q t → aux_sym_2031 q 1 ((N₁ : aux_sym_1633 p) • t.1) := fun q s ⟨_, _, F, a, o, _⟩ t e => aux_lem_33449 e (by
    have := ((aux_sym_5111.1 aux_sym_1254 q).1.aux_lem_3202 (aux_lem_16006 a (b _ o))).aux_lem_3202 (aux_sym_5111.1 aux_sym_1254 q).2
    rwa [mul_smul_comm, smul_mul_assoc] at this)
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, r⟩ := h P γ θ g N N₁ (⨅ q, ((T q).map ((ev q).comp φ)).comap (ev q)) d (fun t m => by
    choose s m e using Subgroup.mem_iInf.1 m
    refine ⟨aux_lem_7250 fun q => e q ▸ aux_lem_29620 _ ((hw.mul (aux_lem_29620 _ (m q).1)).mul (hw.aux_decl_130 w.mul_inv)), aux_decl_359.2 ⟨d.hg.2.1.1, fun q => ⟨k q _ (m q) _ (e q),
      k q _ ((T q).inv_mem (m q)) _ (by rw [map_inv, map_inv, map_inv]; exact congrArg _ (e q))⟩⟩, fun η a => Units.ext (aux_eq_lem_4159 fun q =>
        congrArg Units.val (show ev q _ = ev q _ from ?_))⟩
    have := (((m q).2.1 η a).map (MulAut.conj w)).map (ev q)
    rw [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
    rw [map_mul, map_mul, ← e q]
    exact this) ι s t (fun i m => Subgroup.mem_iInf.2 fun q => ⟨_, by
      split_ifs with a; exacts [one_mem _, ⟨(hx i m).1, (hx i m).2.1, _, a, (hx i m).2.2⟩], (ht i q).symm⟩) l
  refine ⟨i, aux_sym_3, j, aux_sym_4182, ne, fun q a => ?_⟩
  have a1 := ht i q
  have a2 := ht j q
  rw [if_neg fun b => a (b.mul_right _)] at a1
  rw [if_neg fun b => a (b.mul_left _)] at a2
  have : ∀ i j, ev q (t i) = ev q (φ (x i)) → ev q (t j) = ev q (φ (x j)) → aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) →
      aux_sym_2031 q 1 (g⁻¹ * φ ((x i)⁻¹ * x j) * g).1 := fun i j a b r u v =>
    aux_eq_lem_16118 (show ev q (g⁻¹ * ((t i)⁻¹ * t j) * g) = ev q (g⁻¹ * φ ((x i)⁻¹ * x j) * g) by simp only [map_mul, map_inv, a, b]) u v ▸
      (aux_sym_5111.1 r q).1 u v
  exact ⟨this i j a1 a2 r, this j i a2 a1 (r.aux_decl_130.aux_decl_157 (by group))⟩
theorem aux_sym_1032 {b u} {W : ℕ → aux_sym_5527 D.n} (bs : AuxStruct50 P b γ.1) (aux_sym_5344 : θ.1 ∈ aux_sym_2902 D p ∧ aux_sym_22 P (P.aux_decl_212 θ.1) ∧ Commute γ θ) (h_step_53478 : aux_sym_574 N θ) (aux_sym_6587 : AuxNs6770 u γ.1)
    (lw : ∀ M, AuxNs34 p M → normDef_41 M (aux_sym_4055 p (aux_sym_3395 (W M).1)) w.1) (Q : aux_sym_5046 D.n ℚ → Prop) (hQ : ∀ s : (aux_sym_5046 D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute (w⁻¹ * η * w) (aux_sym_7971 p s)) {g : aux_sym_5046 D.n ℚ} (lv : AuxNs34 p N₁) (hg : D.Hom D g)
    (cg : aux_sym_4055 p g * θ.1 = θ.1 * aux_sym_4055 p g) (dg : aux_sym_10647 N₁ g) (aux_sym_10248 : ∃ A, aux_sym_3395 (u (N₁ ^ 2)) * g = g * aux_sym_3395 A) :
    Set.encard {Λ : Set (aux_sym_5046 D.n ℚ) | ∃ (s : aux_sym_5046 D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ aux_sym_10647 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s * aux_sym_3395 (W (N₁ ^ 2))⁻¹.1 * g * aux_sym_3395 A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := aux_sym_10647.aux_sym_303 dg
  obtain ⟨A, aux_sym_10248⟩ := aux_sym_10248
  have aux_sym_1247 : AuxNs34 p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have aux_sym_3888 := aux_lem_11155 (p := p) dg
  replace lw := aux_sym_2605.1 (lw _ aux_sym_1247)
  generalize W (N₁ ^ 2) = W at lw
  let V := aux_sym_255 (Int.castRingHom ℚ) W
  have sub : ∀ x y : (aux_sym_5046 D.n ℚ)ˣ, (∀ q : auxDef_9580 p, q.1.1 ∣ N₁ → aux_sym_2031 q 1 ((aux_sym_7971 p g)⁻¹ * (w * aux_sym_7971 p (x⁻¹ * y) * w⁻¹) * aux_sym_7971 p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * aux_sym_3395 A) →
      ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * aux_sym_3395 A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := aux_lem_29426 {q : auxDef_9580 p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((aux_lem_1182 (x := aux_sym_7971 p V * w⁻¹) aux_sym_3888 (aux_sym_2605.2 fun q => ?_) q).aux_lem_3202 (k q m)).aux_lem_3202 (aux_lem_1182 (x := w * aux_sym_7971 p V⁻¹) aux_sym_3888 (aux_sym_2605.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = aux_sym_7971 p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (aux_sym_5111.1 aux_sym_1254 q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (aux_lem_23385 W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← aux_eq_lem_7517, ← aux_eq_lem_7136, W.mul_inv, K.aux_sym_1308, aux_eq_lem_7028] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, aux_eq_lem_7136, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine aux_sym_6671.aux_sym_8015.aux_decl_160 fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (aux_sym_5046 D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ aux_sym_10647 d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * aux_sym_3395 A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := aux_sym_10647.aux_sym_303 k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 using this
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, r⟩ := aux_sym_10088 h hw aux_sym_1254 (g := aux_sym_7971 p g) ⟨⟨b, bs⟩, aux_sym_5344, aux_lem_29620 _ hg.1, aux_sym_3888, fun q => of_norm_lem_36 aux_sym_3888
    (aux_sym_2605.1 (aux_sym_6587 _ aux_sym_1247.1 aux_sym_1247.2.2) q).symm (aux_lem_16691 ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((aux_eq_lem_7517 _ _).symm.trans
      ((congrArg _ aux_sym_10248).trans (aux_eq_lem_7517 _ _)))).trans ((aux_sym_7971 p g).inv_mul_cancel_left _))) (aux_lem_23385 A)), h_step_53478.aux_decl_157 (by rw [mul_assoc, ← show aux_sym_7971 p g * θ = θ * aux_sym_7971 p g from Units.ext cg, inv_mul_cancel_left])⟩
    (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, aux_sym_7850 N₁ A⟩) s x F (fun i m =>
      let ⟨_, _, A, B, a, b⟩ := aux_sym_647 i m; ⟨(x1 i m).1, hQ _ (x1 i m) (aux_sym_9368 i m), ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : auxDef_9580 p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((aux_sym_9616 i aux_sym_3).mul_left (aux_sym_9616 j aux_sym_4182)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((aux_sym_3929 i aux_sym_3).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (aux_sym_3929 j aux_sym_4182).symm))

end aux_sym_6671.aux_sym_4504.aux_sym_8015
