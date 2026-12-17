import Proofs.Matrix.MatrixSubmoduleLinearMapEq56

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_4504 aux_sym_4504.K aux_sym_4504.A Complex IsLocalRing Filter
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79 aux_sym_10430)
variable {n l p : ℕ}

def aux_sym_8367 (H : AuxNs4060 n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def aux_sym_5458 (e : Loc p) (H : AuxNs4060 n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.ringHomDef_149 (aux_sym_78 u v) = (aux_sym_78 u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((aux_sym_78 u (H.wt a)).1 - aux_sym_78 u (H.wt b))) ∧
    IsUnit ((aux_sym_78 u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem aux_decl_321 (w : auxDef_6781) (e : Loc p) {H : AuxNs4060 n l} {s op m ν h k ν₁} (r : AuxNs6463 H s op m ν h) (hk : k ∈ s) (h_step_23250 : 8 < p)
    (g : ∀ t, aux_sym_8367 H ν t ≠ 0 → (2 : ResidueField e.W) ^ (aux_sym_8367 H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {h_step_10285 : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.ringHomDef_149 (u k) = u k) (aux_sym_8753 : ∀ v, residue e.W (aux_sym_78 u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (aux_sym_10939 : aux_sym_78 u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((h_step_10285 ^ j).1 - 1))
    (aux_sym_7014 : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.ringHomDef_149 (ζ o) = ζ o)
    (aux_sym_619 : residue e.W (ζ k) = residue e.W h_step_10285 ^ (ε k : ℤ) ∧ e.ringHomDef_149 (ζ k) = (ζ k)⁻¹.1) : aux_sym_5458 e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using ne_zero_of_prime_lem_17 e.v.hp.1 (aux_eq_zero_lem_548 w e) two_ne_zero (by simpa using h_step_23250.trans' (by norm_num))
  have c := r.aux_sym_3150 k (r.aux_sym_638 k hk)
  have L : ∀ v, aux_sym_78 (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = aux_sym_78 u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [aux_sym_10.aux_eq_lem_4575, prod_eq_of_finset_lem_25]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have aux_sym_6097 : aux_sym_78 u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, aux_sym_10939, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.aux_decl_262 hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have aux_sym_3459 : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.ringHomDef_149 (aux_sym_78 u' v) = (aux_sym_78 u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, aux_lem_6610 u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.ringHomDef_149 : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext aux_sym_619.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.ringHomDef_149 : e.W →* e.W) (ζ o) = ζ o from Units.ext (aux_sym_7014 o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, aux_sym_3459, _root_.zpow_mul, ← aux_sym_619.1, ← aux_sym_3459, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← aux_sym_6097, sub_eq_add_neg, ← neg_smul, aux_sym_10.aux_eq_lem_11489]
    simp only [aux_sym_78, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), aux_sym_10.aux_eq_lem_11489, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := aux_eq_lem_13674 w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.ringHomDef_149, map_one, one_mul] at z'
    have aux_sym_5270 : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.aux_sym_2926 a; have := c.aux_sym_2926 b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have aux_sym_9445 : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have aux_sym_3129 : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [aux_sym_8367, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.aux_decl_262 a t b, mul_zero], (r.aux_sym_3150 o (r.aux_sym_638 o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [aux_sym_8367, Finset.sum_eq_zero fun o t => by rw [aux_sym_3129 o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, aux_sym_8753, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, aux_sym_5270]; simp) fun q => by
          rw [aux_sym_3459, (aux_sym_7014 o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], aux_sym_9445, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [aux_sym_8367, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [aux_sym_6097, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
theorem complex_eq_lem_746 {n l} (H : AuxNs4060 n l) (u : Fin l → e.Wˣ) : aux_sym_4323 e (aux_sym_2003 H u) = aux_sym_2003 H fun k => Units.map (aux_sym_7538 e.toLoc : e.W →* ℂ) (u k) := eq_of_ring_hom_lem_253 H (aux_sym_7538 e.toLoc) u
variable (e) in
def AuxStruct196 : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.ringHomDef_149 z = z → ∃ (θ : aux_sym_5046 D.n ℚ) (u : Fin e.l₀ → e.Wˣ), AuxStruct26 D p θ ∧
  aux_sym_79 θ D.y₀ = D.y₀ ∧ aux_decl_38 θ * e.P₀ = e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ u) ∧ (∀ k, e.ringHomDef_149 (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (aux_sym_78 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : aux_sym_5908) V, aux_sym_9454 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → aux_sym_78 u w = 1)
variable {s op m ν h k T} (t : AuxStruct23 e) (r : AuxNs6463 e.H₀ s op m ν h) (aux_sym_6407 : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, aux_sym_3505 e.P₀ σ a k) (aux_sym_1211 : k ∈ s)
  (hT : aux_sym_13 T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ aux_sym_8738 o ∨ v = e.P₀ *ᵥ aux_sym_8738 (op o)})
include t r aux_sym_6407 aux_sym_1211
theorem AuxStruct23.aux_sym_357 (aux_sym_8840 : complexDef_388) (h_step_23250 : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.ringHomDef_149 (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : aux_sym_3583 D.n e.W) (k : ℕ),
      (∀ (σ : aux_sym_5908) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.ringHomDef_149 (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : aux_sym_3583 D.n ℚ) (x' : aux_sym_3583 D.n e.W), aux_sym_135 (aux_sym_8218 a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.ringHomDef_149 (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, aux_sym_3505 e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      aux_sym_135 y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ aux_sym_135 D.y₀ ∧
      aux_sym_135 y - aux_sym_135 D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ aux_sym_8738 o ∨ v = e.P₀ *ᵥ aux_sym_8738 (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.ringHomDef_149 (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : aux_sym_5908, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (aux_sym_7538 e.toLoc (ζ o)) = aux_sym_7538 e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.aux_sym_638 k aux_sym_1211
  have aux_sym_6253 : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.ringHomDef_149 b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ ne_zero_of_prime_lem_17 e.v.hp.1 (aux_eq_zero_lem_548 t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.ringHomDef_149, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := aux_sym_6253 2 two_ne_zero (by omega)
  choose! aux_sym_3 m1 aux_sym_1112 using fun o u => aux_sym_6253 (m o) (r.aux_sym_3150 o (r.aux_sym_638 o u)).ne (hm o u)
  choose! aux_sym_4684 d1 d2 using fun o u => aux_sym_4423 t.w e.toLoc aux_sym_8840 (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have aux_sym_2701 : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.aux_sym_3150 _ (r.aux_sym_3150 o u).aux_lem_193).aux_sym_191, (r.aux_sym_3150 o u).aux_sym_191, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.aux_sym_3150 o (r.aux_sym_638 o u)
    have c1 := c.aux_sym_4350
    have c2 := c.two
    have := r.aux_decl_262 v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, aux_sym_2778, y2⟩ := ap {a | ∃ σ, aux_sym_3505 e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * aux_sym_4684 (op a) * aux_sym_3 (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.aux_lem_29957 (d.aux_lem_12147 q ((d.sj σ).aux_sym_4381 q ((d.sj _).aux_ne_zero_lem_383 u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.aux_lem_29957 q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, aux_sym_1112 _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((aux_sym_6407 i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((aux_sym_6407 i).1 ⟨_, a.1, .inr (aux_sym_2701 i a.2).symm⟩)]⟩
  have aux_sym_5026 : aux_sym_9324 e.P₀ fun i => aux_sym_7538 e.toLoc (y i) := by have := d.aux_lem_963 a₁; rwa [aux_sym_2778, d.aux_sym_326] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.aux_ne_zero_lem_719
  have aux_sym_10648 := d.aux_sym_3679 r m₀ (fun o u => n₀ o (r.aux_sym_638 o u)) aux_sym_5026
  have c₀ := d.aux_sym_741 (M.aux_sym_3800 (aux_sym_7515 m₀))
  have r₀ := d.aux_lem_963 a₀
  choose! aux_sym_2730 aux_sym_10153 aux_sym_5336 aux_sym_5555 using fun o u => aux_sym_111 t.w e.toLoc (c := aux_decl_274 e.H₀ o (e.P₀⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a₀))) (by
    rw [aux_lem_31898, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (mem_of_matrix_complex_lem_16 (t.aux_sym_6188 (A := e.K) fun w => w.1.2).2 (fun j => LT.aux_eq_lem_16066 a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.aux_sym_638 o u)) (d.aux_eq_lem_4203 r₀ c₀ (d.aux_lem_3729 t.aux_sym_178.1))
  generalize e.P₀⁻¹ *ᵥ aux_sym_135 (aux_sym_8218 a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, aux_sym_4298, z, aux_sym_7014, aux_sym_619⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually aux_sym_10648).and
      (eventually_all.2 fun o => eventually_gt_atTop (aux_sym_2730 o).toNat)).exists
  have aux_sym_2030 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (aux_decl_421 e.toLoc)
  push_cast at aux_sym_7014 aux_sym_619
  have hx : ∀ o ∈ s, aux_sym_7538 e.toLoc (p * (aux_sym_10153 o * p ^ (N - aux_sym_2730 o - 1).toNat)) = p ^ N * aux_decl_274 e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [aux_sym_5555 o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (aux_decl_421 e.toLoc)]
    congr 2; omega
  have aux_sym_2616 : aux_sym_7538 e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (aux_sym_7538 e.toLoc) f1)
  have aux_sym_2634 : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * aux_decl_274 e.H₀ o x₀) ^ 2 + m o / 2 * aux_sym_7538 e.toLoc (y o) * aux_sym_7538 e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, aux_sym_7014 o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 aux_sym_7858 using fun o u => d2 o u ((p * (aux_sym_10153 o * p ^ (N - aux_sym_2730 o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, aux_sym_5336 o u, f2, (y2 _).1]) (by
      have aux_sym_1323 := (aux_iff_lem_148 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have aux_sym_1492 := (aux_iff_lem_148 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at aux_sym_1323
      rw [if_neg (on o u), aux_sym_2701 o (r.aux_sym_638 o u), if_pos ⟨u, (r.aux_sym_3150 o (r.aux_sym_638 o u)).aux_lem_193⟩] at aux_sym_1492
      rw [map_add, map_pow, map_mul, map_natCast, aux_eq_zero_lem_548 t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, aux_sym_1323, aux_sym_1492, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * aux_sym_3 o * aux_sym_4684 o) * f1 + aux_sym_4684 o * m1 o u))
    (by rw [aux_sym_2634 o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, aux_sym_2616, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.aux_sym_7321 (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, aux_sym_3505 e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * aux_decl_274 e.H₀ o x₀)
    (fun i => aux_sym_7538 e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (aux_sym_10153 o * p ^ (N - aux_sym_2730 o - 1).toNat) : e.W)).1 (by
        simp [aux_eq_zero_lem_548 t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (aux_sym_7538 e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((aux_sym_6407 _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((aux_sym_6407 _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, aux_sym_2634 o u, ?_, ?_⟩
      · simpa [← e1 o u, aux_sym_2616, div_eq_mul_inv] using aux_mem_lem_902 e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using aux_mem_lem_902 e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, aux_sym_4298, g, g1, ζ, ε, ?_, ?_, aux_sym_7858, fun σ o u => ?_⟩
  · rw [aux_sym_619, g2 _ (d.aux_sym_741 (M.aux_sym_3800 e.aux_sym_7269.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [aux_sym_619, mulVec_add, d.aux_sym_9299, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have aux_sym_6347 : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (aux_decl_274 e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (aux_sym_7538 e.toLoc (y o) • aux_sym_8738 o + aux_sym_7538 e.toLoc (y (op o)) • aux_sym_8738 (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.aux_decl_262 a u b]; simp, (r.co o).2,
      (r.aux_sym_3150 o (r.aux_sym_638 o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.aux_exists_lem_231 σ o
  obtain ⟨_, q'⟩ := (aux_sym_6407 o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', aux_sym_1492⟩ := (aux_sym_6407 o₁).2 ⟨_, d.aux_lem_29957 q q' f⟩
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := d.aux_sym_9405 r r₀ c₀ aux_sym_5026 u u' (aux_sym_1492.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [aux_sym_6347 o u, aux_sym_6347 o' u', e2 o u, e2 o' u', eq_of_complex_lem_864, map_add, eq_of_complex_lem_864, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, aux_sym_2634 o u, aux_sym_2634 o' u', map_add, aux_sym_8421, map_pow, map_mul, mul_pow, aux_sym_9222, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem AuxStruct23.aux_sym_5344 (aux_sym_10648 : AuxStruct196 e) {h_step_20693} (z : ∀ a σ, aux_sym_3505 e.P₀ σ a k → e.H₀.wt a ⬝ᵥ h_step_20693 = 0) {b : e.Wˣ} (c : e.ringHomDef_149 b = b) : ∃ (θ : aux_sym_5046 D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    AuxStruct26 D p θ ∧ aux_decl_38 θ * e.P₀ = e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ u) ∧ (∀ k, e.ringHomDef_149 (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (aux_sym_78 u w).1 - (b ^ (w ⬝ᵥ h_step_20693)).1) ∧
      aux_sym_78 u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, aux_sym_3505 e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (aux_sym_4323 e (aux_sym_2003 e.H₀ u)) g) ∧
      (∀ x ∈ D.aux_sym_179 T D.y₀, AuxNs6498.aux_sym_79 θ x = x) ∧ ∀ α, AuxNs6498.AuxNs5559 D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, aux_sym_6438⟩ := aux_sym_10648 h_step_20693 b 1 c
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := t.d.aux_sym_5344 r aux_sym_6407 (r.aux_sym_638 k aux_sym_1211) hT (a2.trans (congrArg _ (complex_eq_lem_746 _ _))) z fun w q =>
    Units.ext ((eq_of_ring_hom_lem_125 _ _ _).symm.trans (by rw [(aux_sym_6438 w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (aux_sym_6438 w).1, Units.ext (aux_lem_11062 e.toLoc ((eq_of_ring_hom_lem_125 _ _ _).trans (by rw [aux_sym_8407]; simp))),
    fun g q => complex_eq_lem_746 e.H₀ u ▸ aux_sym_6691 g (aux_sym_2393 (fun i a b _ _ => aux_mem_lem_1901 a b (Subring.mem_top _)) q), aux_sym_5404, aux_sym_9087 _ _⟩
omit t r aux_sym_6407 aux_sym_1211 hT
theorem aux_lem_3295 (w : auxDef_6781) (aux_sym_8840 : complexDef_388) (ap : AuxNs3054) (aux_sym_8905 : primeComplexDef_6) (aux_sym_10648 : AuxNs6120) (aux_sym_3644 : auxDef_3777) (rk : submoduleComplexDef_28) : aux_sym_8900 := fun D C g aux_sym_10991 => by
  classical
  have d := aux_lem_18882 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.aux_lem_22895 f
  choose h hh using fun o => aux_exists_lem_4 d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := aux_sym_1952 aux_sym_8840 (fun (J : Finset _) π => AuxStruct245 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ aux_sym_8738 i = if i ∈ J then aux_sym_8738 i else 0)
    (fun J π π' a b => sub_eq_zero.1 (AuxStruct245.aux_decl_388 g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (aux_sym_8738 i) = aux_sym_8738 i := funext fun j => show σ (aux_sym_8738 i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← eq_of_matrix_complex_lem_243, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g aux_sym_10991
  obtain ⟨c₃, -, h₃⟩ := aux_sym_10648 D C g aux_sym_10991
  obtain ⟨ν₁, c₄, h₄⟩ := aux_sym_10162 (aux_sym_8367 g.H₀ ν)
  obtain ⟨h_step_17870, -, h₅, -⟩ := d.σ.aux_sym_5889
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + 8, by omega, fun p _ e u l F aux_sym_4369 i f aux_sym_4243 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : AuxStruct196 e := h₃ p e u (by omega)
  subst u
  have t : AuxStruct23 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (aux_eq_zero_lem_548 w e.toLoc)
  have fr := (aux_iff_lem_1748 (s := e.toAuxStruct242)).1 aux_sym_4369.fr.1
  have q := d.aux_lem_31087 fr aux_sym_4369.fr.2.2
  obtain ⟨V, aux_sym_5312⟩ := q.aux_sym_5312
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.aux_sym_4381 a₀ f
  obtain ⟨s, r, aux_sym_1211, aux_sym_6407⟩ := d.aux_sym_1032 (fun o f => (aux_sym_3644 D _ _ _ _ aux_sym_10991 d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, aux_sym_6833⟩, W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_3644 D _ _ _ _ aux_sym_10991 d k f₀
  obtain ⟨k₁, r₁⟩ := d.aux_exists_lem_231 σ₁ k
  have f₁ := (d.sj σ₁).aux_ne_zero_lem_383 r₁ f₀
  obtain ⟨T, aux_sym_10299, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => aux_sym_6833 (by rw [d.aux_eq_lem_13480 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (aux_sym_6407 a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.aux_lem_29957 u (d.aux_lem_12147 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.aux_lem_29957 u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_step_31248, h_step_20213, h_step_40393⟩ := aux_sym_3763 (aux_sym_5284 e.hH.1) (W := W.map (aux_sym_4323 e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.aux_sym_625 x
    exact ⟨_, aux_sym_3055 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ aux_sym_8738 j = aux_sym_8738 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_step_20213 _ (h_step_31248 (aux_sym_8738 j))
    conv_lhs at b => rw [cd.aux_sym_139 e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.aux_sym_139 e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have aux_sym_9551 : ∀ j a, aux_sym_7538 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (aux_sym_7538 e.toLoc) *ᵥ aux_sym_8738 j) a := fun j a => by simp
  have aux_sym_3081 : aux_sym_6941 e.H π i := ⟨aux_lem_22595 ((aux_sym_561 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_step_20213 _ (h_step_31248 x)))),
    fun y => aux_lem_22595 (by
      rw [aux_sym_561, aux_sym_561, show aux_sym_4323 e (ad e.H.L e.W y) = ad e.H.L ℂ (aux_sym_7538 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show aux_sym_7538 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => aux_lem_11062 e.toLoc (by
        rw [aux_sym_9551, h_step_20213 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, aux_sym_2416, (mulVec_mulVec _ _ _).trans (q.aux_sym_139 a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_step_10285, aux_sym_7014, aux_sym_619⟩ := (aux_sym_8840.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, aux_sym_8248⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using ne_zero_of_prime_lem_17 e.v.hp.1 (aux_eq_zero_lem_548 w e.toLoc) two_ne_zero (by omega))
  have aux_sym_3459 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.ringHomDef_149 (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← aux_sym_8248]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.ringHomDef_149 : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [aux_sym_8248, map_ofNat]))))⟩
  obtain ⟨y, aux_sym_4298, g, g1, ζ, ε, aux_sym_2778, y2, e1, e2⟩ := t.aux_sym_357 r aux_sym_6407 aux_sym_1211 aux_sym_8840 (by omega) (fun o u => (h₅ (r.aux_sym_3150 o (r.aux_sym_638 o u))).trans_lt (by omega))
    (fun o => if o = k then h_step_10285 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using aux_sym_7014, fun z => ((aux_sym_619 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : aux_sym_8367 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [aux_sym_8367, (r.aux_sym_3150 o (r.aux_sym_638 o u)).aux_sym_191, Finset.sum_empty]; module
      exact ⟨by simpa using (aux_sym_3459 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.aux_sym_638 o u)) (by
        rw [← z, (aux_sym_3459 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, -⟩ := t.aux_sym_5344 r aux_sym_6407 aux_sym_1211 hT nm (h_step_20693 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (aux_sym_6407 a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.aux_decl_262 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.aux_sym_3150 o (r.aux_sym_638 o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.aux_sym_3150 o (r.aux_sym_638 o v)).aux_sym_191, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [aux_sym_8248, map_ofNat])
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_decl_321 w e.toLoc r aux_sym_1211 (by omega) h₄ (ε := ε) (ζ := ζ) aux_sym_6691 (fun v => ((aux_iff_lem_148 w e.toLoc).2 (aux_sym_5404 v)).trans (aux_sym_3459 _).1) aux_sym_9087 aux_sym_619
    (fun o u b => by simpa [b, (aux_sym_3459 _).1] using e1 o u) (by simpa using e1 k aux_sym_1211)
  have γ := (aux_sym_5889 d.σ).1
  obtain ⟨g', g2, gg⟩ := aux_sym_10.aux_lem_11867 γ.toAuxStruct77 g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, aux_sym_3505 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    aux_sym_2393 fun i a _ _ c => aux_mem_lem_2281 a (AddSubgroup.mem_top _) c
  have lm := d.aux_decl_389.mul (aux_iff_lem_1783.2 (γ.aux_lem_22736 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := aux_sym_10.aux_eq_lem_16063 d.r gg
  have h_step_16599 := mul_eq_one_comm.1 pp
  have aux_sym_5026 := fun σ => aux_sym_138 r lm pp (fun o => Units.map (aux_sym_7538 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = aux_sym_4323 e (aux_sym_2003 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [complex_eq_lem_746, aux_sym_2003]; simp only [map_prod, map_zpow, prod_eq_of_finset_lem_25]] at aux_sym_5026
  have ra' : ∀ σ : aux_sym_5908, (e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← aux_sym_10.aux_sym_1641, aux_sym_561, ← mul_assoc (_ * g), mul_assoc _ g, ← (aux_sym_7089 g g1).eq, ← mul_assoc e.P₀, ← aux_sym_8407, mul_assoc (aux_decl_38 θ₁), mul_assoc (aux_decl_38 θ₁),
      mul_assoc (aux_decl_38 θ₁), Matrix.map_mul, aux_sym_5026, show (aux_decl_38 θ₁).map σ = aux_decl_38 θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.aux_sym_6188 (A := e.w.V.toSubring) (aux_mem_lem_902 e.toLoc)
  have aux_sym_4725 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (aux_sym_8248 ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    aux_lem_5108 (aux_lem_5108 (aux_lem_5108 c.1 (aux_mem_lem_2079 aux_sym_4725 (le g1))) fun _ _ => aux_mem_lem_902 e.toLoc _) (aux_lem_5108 (aux_mem_lem_2079 aux_sym_4725 (le g2)) c.2)
  obtain ⟨θ', t1, t2, aux_sym_9222⟩ := aux_sym_8905 D p e.w _ _ y aux_sym_4298 e.v.hp.1 (aux_iff_lem_1783.1 ((lm.mul (aux_iff_lem_1783.2 (complex_eq_lem_746 e.H₀ u ▸ aux_sym_10.aux_lem_24200 _))).mul (lm.aux_decl_130 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_16599, one_mul, ← mul_assoc (aux_sym_4323 e _), ← aux_sym_561, aux_sym_10.aux_eq_lem_13438,
      show aux_sym_4323 e (1 : aux_sym_5046 D.n e.W) = 1 from map_one (aux_sym_7538 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [aux_sym_2778, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_step_16599, one_mulVec, ← mulVec_mulVec, complex_eq_lem_746,
      aux_eq_lem_11212 (d.aux_sym_741 (M.aux_sym_3800 e.aux_sym_7269.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, aux_sym_8244, aux_sym_10718⟩ := q.aux_sym_502 (aux_sym_2393 (fun i a b _ _ => aux_mem_lem_1901 a b (Subring.mem_top _)) g2)
  have aux_sym_1654 : g₀ * aux_sym_4323 e F = aux_sym_4323 e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_10718, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have aux_sym_5955 : ∀ u, aux_sym_4323 e F * e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ u) = aux_sym_4323 e (aux_sym_2003 e.H fun k => aux_sym_78 u (V k)) * (aux_sym_4323 e F * e.P₀) := fun u => by
    rw [complex_eq_lem_746, complex_eq_lem_746, aux_sym_5312.aux_sym_2003]
    exact congrArg (aux_sym_2003 e.H · * _) (funext fun k => Units.ext (eq_of_ring_hom_lem_125 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.aux_lem_22895 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 aux_sym_5026 ra' en c aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_3459 hc hh
  refine ⟨T, θ', fun j => (aux_sym_78 u (e.H.wt j ᵥ* V)).1, π, y, ⟨aux_sym_4298, aux_lem_33201.2 fun φ => ?_⟩, g₀, aux_sym_8244, aux_sym_10299, aux_sym_3081, ⟨t2, aux_sym_9222, aux_iff_lem_1748.2 (fr.aux_sym_4629 ((aux_sym_5889 e.hH.1).1.aux_lem_22736 aux_sym_8244)
    (aux_iff_lem_1783.1 (lm.mul (d.aux_decl_389.aux_decl_130 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.aux_sym_4565, one_mul, pp]) (by simp only [aux_sym_2778, ← mulVec_mulVec]) aux_sym_1654), ?_,
      fun a b ne => ?_, fun a z => by simp [z, aux_sym_10.aux_eq_lem_6508], fun a => ?_⟩, ⟨i, aux_sym_3081, by simpa only [← aux_sym_5312 i k a₀] using aux_sym_7098⟩, fun ν₂ b aux_sym_6806 aux_sym_6682 => ?_⟩
  · convert aux_lem_3956.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [aux_sym_135]
  · rw [aux_sym_1654, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_16599, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_5955]
    simp only [aux_sym_2003, eq_of_matrix_lem_849, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', aux_sym_9368⟩ := q.row b
    simpa only [← aux_sym_5312 _ _ x1, ← aux_sym_5312 _ _ aux_sym_9368] using s2 a' b' fun z => ne (q.aux_eq_lem_5298 x1 aux_sym_9368 z)
  · obtain ⟨b, x1⟩ := e.hH.1.aux_mem_lem_2390 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, aux_eq_lem_4051, sub_vecMul, smul_vecMul, ← aux_sym_5312 i k a₀, ← dotProduct_mulVec, q.aux_sym_5928 aux_sym_5312 a₀ ci (r.aux_sym_3150 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, aux_eq_lem_14259, aux_sym_4243, mul_zero, sub_zero]
  obtain ⟨h_step_20693, rfl, x1, -⟩ := q.lift aux_sym_5312 ν₂
  obtain ⟨θ, v, v1, v2, v3, aux_sym_5719, -, aux_sym_3314, v6, h_step_35123⟩ := t.aux_sym_5344 r aux_sym_6407 aux_sym_1211 hT nm (h_step_20693 := h_step_20693) (fun a σ u => by
    have x0 := (aux_sym_5312.aux_decl_262 a₀ h_step_20693).trans aux_sym_6806.1
    rcases aux_sym_9490 σ with ⟨o, z, aux_sym_9368, aux_sym_9616⟩ | aux_sym_9368
    · obtain rfl := d.aux_eq_lem_5961 u (d.aux_lem_18319 aux_sym_9616) f₀
      exact aux_sym_9368.elim (fun aux_sym_9368 => aux_sym_9368 ▸ x0) fun aux_sym_9368 => by rw [aux_sym_10.aux_eq_lem_16109 aux_sym_9368, x0, neg_zero]
    by_cases! o : ∃ j, (aux_sym_4323 e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (aux_sym_5312.aux_decl_262 o h_step_20693).trans (aux_sym_6806.2 j (funext fun b => aux_lem_11062 e.toLoc ((aux_sym_9551 j b).trans ((congrFun (h_step_40393 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, aux_sym_9616, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ aux_sym_8738 k)) z
      rw [aux_sym_9368 z aux_sym_9616, mulVec_zero, d.aux_eq_lem_13480 u f₀, mulVec_smul, mulVec_mulVec, q.aux_sym_139 o (q.aux_ne_zero_lem_383 o ((d.sj σ).aux_ne_zero_lem_383 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) aux_sym_6682
  refine ⟨θ, _, aux_sym_3795 (u := fun k => aux_sym_78 v (V k)) fun k => aux_lem_6610 v3 _, v1, ?_, fun a a' => ?_, aux_lem_29068 ?_, v6, h_step_35123⟩
  · rw [← Matrix.mul_one (_ * aux_decl_38 θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_decl_38 θ), v2, ← Matrix.mul_assoc, aux_sym_5955, aux_sym_561, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [aux_sym_2003, AuxNs4060.aux_sym_9569, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [eq_of_matrix_lem_849, dotProduct_mulVec]; exact aux_sym_5719 _, dvd_zero _]
  · have aux_sym_9368 : aux_decl_38 θ = e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have aux_sym_9616 : Commute (aux_sym_4323 e (aux_sym_2003 e.H₀ v)) (aux_sym_4323 e (aux_sym_2003 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← aux_sym_561, ← aux_sym_561, aux_sym_10.aux_sym_1641, aux_sym_10.aux_sym_1641, mul_comm]
    have aux_sym_647 := (((aux_sym_3314 g g1).mul_right aux_sym_9616).mul_right (aux_sym_3314 g' g2)).eq
    rw [aux_eq_lem_12289, aux_eq_lem_12289, t1, aux_sym_9368]
    linear_combination (norm := noncomm_ring) e.P₀ * aux_sym_647 * e.P₀⁻¹            + e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ v) * d.aux_sym_4565 * g * aux_sym_4323 e (aux_sym_2003 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ u) * g' * d.aux_sym_4565 * aux_sym_4323 e (aux_sym_2003 e.H₀ v) * e.P₀⁻¹

end aux_sym_6671.aux_sym_6390.aux_sym_8820
