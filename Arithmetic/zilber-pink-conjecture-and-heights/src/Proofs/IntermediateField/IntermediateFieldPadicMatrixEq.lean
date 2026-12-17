import Proofs.IntermediateField.IntermediateFieldValuationPadicMem
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Galois.GaloisIntermediateFieldNumberField62

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.A
open Matrix Complex PadicInt
open aux_sym_7836 (AuxNs5604)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem eq_of_complex_lem_251 (v : AuxNs5604 p) {σ : aux_sym_5908} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem aux_sym_4391 (aux_sym_1818 : primeComplexDef_7) (u : aux_sym_10408 p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (aux_sym_1818 p u a h2).2 ((aux_sym_1818 p u a h2).1 fun _ s => eq_of_complex_lem_251 u.v s.1 ha) (eq_of_complex_lem_251 u.v (fun a => (u.v.fr a).1) ha)
theorem aux_sym_7285 {D : AuxStruct54} {C : D.AuxNs171} {u : aux_sym_10408 p} {w : AuxNs6498.aux_sym_360 p} (e : aux_sym_4191 u w) {y : aux_sym_3583 D.n ℝ} (g : AuxNs2521.aux_sym_8606 C u.v y) : AuxNs6498.auxDef_8790 w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : aux_sym_7836.aux_sym_225 C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (aux_sym_117 e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev aux_sym_4076 (p : ℕ) [Fact p.Prime] : aux_sym_5908 →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem aux_lem_20580 (σ : aux_sym_5908) : complexDef_562 σ (aux_sym_4076 p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem aux_sym_3310 {σ : aux_sym_5908} {z : ℤ_[p]ˣ} (h : complexDef_562 σ z) : z = aux_sym_4076 p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (aux_lem_20580 σ i _ r.pow_eq_one))))
def aux_sym_5205 (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : aux_sym_5908) : aux_sym_5046 n ℤ_[p] := diagonal fun _ => (aux_sym_4076 p σ ^ w).1
theorem aux_sym_299 (u : aux_sym_10408 p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.aux_sym_1701 {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem aux_lem_29274 (u : aux_sym_10408 p) (w : ℤ) : u.aux_sym_96 ∅ (aux_sym_5205 p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [aux_sym_5205], fun σ _ τ _ => by
    simp [aux_sym_5205, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, aux_sym_299 u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (aux_sym_4076 p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← aux_lem_20580 σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (aux_sym_4076 p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (aux_sym_4076 p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (aux_sym_4076 p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (aux_sym_4076 p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, aux_sym_5205, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : aux_sym_10408 p → (aux_sym_5908 → aux_sym_5046 n ℤ_[p]) → aux_sym_5046 n ℂ} (s : AuxNs3605 S) (u : aux_sym_10408 p) {ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]} (r : u.aux_sym_96 ∅ ρ) (P : aux_sym_5046 n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (aux_decl_331 (ρ σ)).map u.j = u.j (aux_sym_4076 p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.aux_sym_4255 u ∅ ρ _ _ r (aux_lem_29274 u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, aux_decl_331, aux_sym_5205, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (aux_sym_4076 p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (aux_sym_4076 p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (aux_lem_29274 u w) fun σ _ z c => by rw [aux_sym_3310 c]; rfl, smul_eq_diagonal_mul]
theorem aux_sym_3763 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y ∧ D.aux_sym_68 y * D.pm y = 0 ∧ D.pm y * D.aux_sym_68 y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.aux_sym_68 y = I • D.aux_sym_905 y := by
  have c : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := L.complex_eq_lem_155 (connectedComponentIn_subset _ _ h)
  have a : D.aux_sym_905 y ^ 2 = -(I • D.aux_sym_905 y * I • D.aux_sym_905 y) := by simp [pow_two, smul_smul]
  have b : I • D.aux_sym_905 y * (I • D.aux_sym_905 y * I • D.aux_sym_905 y) = I • D.aux_sym_905 y := by
    rw [← neg_neg (I • D.aux_sym_905 y * I • D.aux_sym_905 y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [AuxStruct54.aux_sym_68, AuxStruct54.pm, a]
  generalize I • D.aux_sym_905 y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem aux_sym_8012 (aux_sym_1818 : primeComplexDef_7) (tor : H.auxDef_11570) (aux_sym_1734 : AuxNs5964.auxDef_13856) (good : AuxNs5964.auxDef_1748) (aux_sym_8331 : primeDef_57) (aux_sym_9226 : auxDef_14146) (aux_sym_8472 : auxDef_5913) (cyc : auxDef_13288) (S : aux_sym_10109)
    (h_step_8809 : aux_sym_4504.primeComplexDef S) (con : auxDef_7877 S) : mvpolyAevalDef_98 S := fun D aux_sym_10991 y k aux_sym_7472 r aux_sym_6612 => by
  obtain ⟨g, c, ζ, z, h_step_8809⟩ := h_step_8809 D aux_sym_10991
  obtain ⟨c', ζ', z', con⟩ := con D aux_sym_10991
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g aux_sym_10991
  have le : D.aux_decl_364 D.y₀ ≤ g.𝔱 := sInf_le g.aux_sym_7269.1.2
  have cm : D.aux_sym_3590 D.y₀ := ⟨g.aux_sym_7269.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.aux_sym_7269.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, aux_sym_4889, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, aux_sym_3759, aux_sym_1573⟩ := (good D (S.C D)).1 k y aux_sym_7472
  haveI := aux_sym_7472.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := aux_sym_1734 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have aux_sym_7269 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have aux_sym_7331 : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have aux_sym_1247 : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have aux_sym_2187 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_step_8809 p v (by omega) one.1 (fx _ (aux_sym_7331 _ (.inl rfl)))
  obtain ⟨u, aux_sym_6921, aux_sym_2527⟩ := aux_sym_9226.1 p e.toLoc
  have aux_sym_9569 : aux_sym_4191 u e.w := fun x => by rw [aux_sym_6921]; exact e.aux_sym_3482 x
  have aux_sym_5923 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    aux_sym_4391 aux_sym_1818 u (by omega) (by rw [aux_sym_6921]; exact one.2 a ha)
  have aux_sym_2718 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := aux_sym_5923 a ha; exact (u.hj b).1
  obtain ⟨aux_sym_4141, aux_sym_3644⟩ := aux_sym_8331 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (aux_sym_8472 D (S.C D) p aux_sym_4141 aux_sym_3644).1 u y ⟨aux_sym_7472.1, aux_sym_2718 _ (l1 aux_sym_7472.2.2.1), fun i j => aux_sym_2718 _ (l1 (aux_sym_7472.2.2.2 i j))⟩
  obtain ⟨aux_sym_10320, t₀, -⟩ := (aux_sym_8472 D (S.C D) p aux_sym_4141 aux_sym_3644).1 u _ ⟨h₀.1, aux_sym_2718 _ (aux_sym_1247 h₀.2.2.1), fun i j => aux_sym_2718 _ (aux_sym_1247 (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : aux_sym_10320 = (-ε) • I • aux_sym_135 D.y₀ := by
    obtain ⟨-, ρ, mk, aux_sym_5381, a⟩ := t₀
    obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_3763 h₀.1
    have f := fun σ h => cyc u aux_sym_6921 aux_sym_2527 σ h _ _ (aux_lem_20580 σ) (mk σ h)
    have m1 := fun i j => aux_sym_5923 _ (aux_sym_2187 (hK i j).1)
    have aux_sym_1112 := fun i j => aux_sym_5923 _ (aux_sym_2187 (hK i j).2)
    have aux_sym_3055 := wt aux_sym_3644 u aux_sym_5381 _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have aux_sym_2416 := wt aux_sym_3644 u aux_sym_5381 _ (-ε) aux_sym_1112 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, aux_sym_838, aux_sym_2364, mul_one]; module
    have aux_sym_9490 := wt aux_sym_3644 u aux_sym_5381 (1 - D.aux_sym_68 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (aux_sym_1112 i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, aux_sym_838, aux_sym_2364, mul_one, one_mul, zpow_zero]; module
    apply L.aux_injective_lem_139 (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.aux_sym_8511, L.aux_sym_8511]
    rw [sub_mul, sub_mul, one_mul, aux_sym_3055, aux_sym_2416] at aux_sym_9490
    show _ = _ • I • D.aux_sym_905 D.y₀
    rw [← aux_sym_7726]; push_cast at aux_sym_9490 ⊢
    linear_combination (norm := module) aux_sym_9490
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w aux_sym_4141 Q _ y aux_sym_10320 θ (by omega) (by rw [aux_sym_6921]; exact one.1) (aux_sym_5923 _ (aux_sym_7331 _ (.inr rfl))) aux_sym_9569 aux_sym_3644 q ⟨i, ch⟩
      (aux_sym_7285 aux_sym_9569 (by rw [aux_sym_6921]; exact aux_sym_1573 p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, aux_sym_5381, a⟩ := t
    obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_4504.aux_lem_10096 k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact aux_sym_3644.loc u {x} ρ Q ⟨aux_sym_299 u x1, aux_sym_5381.2.1, fun σ h τ h' => aux_sym_5381.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5381.2.2.2 η h; ⟨b, aux_sym_8407, fun σ h => aux_sym_6691 σ (s h)⟩⟩
      fun σ h => v σ _ (aux_sym_9368 σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end aux_sym_6671.AuxNs2111.A
