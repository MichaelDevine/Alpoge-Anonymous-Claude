import Proofs.Matrix.MatrixDetLinearMap32
import Proofs.Matrix.MatrixSubmoduleLinearMap104

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_4504 aux_sym_4504.K aux_sym_4504.A Complex IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79 aux_sym_10430)
variable {D : AuxStruct54} {l p : ℕ} {𝔱 T : aux_sym_5898 D.n} {H : AuxNs4060 D.n l} {P : aux_sym_5046 D.n ℂ} {k : Fin D.n} {θ : aux_sym_5046 D.n ℚ}

theorem aux_eq_lem_2452 (x) : aux_sym_135 (AuxNs6498.aux_sym_79 θ x) = aux_decl_38 θ *ᵥ aux_sym_135 x := funext fun i => by simp [aux_decl_38, AuxNs6498.aux_sym_79, aux_sym_135, mulVec, dotProduct]
theorem aux_eq_lem_11212 {u x} (h : x ∈ aux_sym_8497 H) : aux_sym_2003 H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [aux_sym_2003, mulVec_diagonal, e, aux_sym_10.aux_eq_lem_6508]
  · simp [aux_sym_2003, mulVec_diagonal, h i e]
theorem aux_lem_29068 {n} : Function.Injective (aux_decl_38 (n := n)) := Matrix.map_injective Rat.cast_injective
theorem prod_eq_of_finset_lem_25 {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    aux_sym_78 (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [aux_sym_78, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => aux_sym_10.aux_eq_lem_4168 (ν o) w (ζ o))
theorem aux_sym_6412.aux_sym_5344 {s op m ν h u h_step_20693} (d : aux_sym_6412 D 𝔱 H P) (r : AuxNs6463 H s op m ν h) (aux_sym_6407 : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, aux_sym_3505 P σ a k)
    (f : H.wt k ≠ 0) (hT : aux_sym_13 T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ aux_sym_8738 o ∨ v = P *ᵥ aux_sym_8738 (op o)})
    (a : aux_decl_38 θ * P = P * aux_sym_2003 H u) (z : ∀ a σ, aux_sym_3505 P σ a k → H.wt a ⬝ᵥ h_step_20693 = 0)
    (b : ∀ w, (∀ (σ : aux_sym_5908) V, aux_sym_9454 H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ h_step_20693 = 0) → aux_sym_78 u w = 1) :
    aux_sym_78 u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, aux_sym_3505 P σ a k ∧ H.wt a = v}, Commute (aux_sym_2003 H u) g) ∧ (∀ x ∈ D.aux_sym_179 T D.y₀, AuxNs6498.aux_sym_79 θ x = x) ∧
      ∀ r M α, AuxNs6498.AuxNs5559 D r M T α → Commute α θ := by
  have aux_sym_7014 : ∀ (σ : aux_sym_5908) V, aux_sym_9454 H H (P⁻¹ * P.map σ) V → ∀ a τ, aux_sym_3505 P τ a k → H.wt a ⬝ᵥ V *ᵥ h_step_20693 = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.aux_decl_262 c, z j _ (d.aux_lem_29957 (d.aux_lem_12147 c ((d.sj σ).aux_sym_4381 c ((d.sj τ).aux_ne_zero_lem_383 e f))) e f)]
  have aux_sym_619 : ∀ a, (∃ τ, aux_sym_3505 P τ a k) → aux_sym_78 u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, aux_sym_7014 σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (aux_sym_3583 D.n ℂ), (∀ x ∈ aux_sym_8497 H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, aux_sym_3505 P τ a k) → P *ᵥ aux_sym_8738 a ∈ W) → aux_sym_13 T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((aux_sym_6407 _).1 ⟨o, u, .inl rfl⟩), e _ ((aux_sym_6407 _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ aux_sym_8497 H, aux_decl_38 θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, aux_eq_lem_11212 c]
  refine ⟨aux_sym_619 k ⟨_, d.aux_lem_3729 (σ := .refl ℂ) rfl⟩, fun g => aux_sym_10.aux_lem_13099 (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => aux_injective_lem_170 ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => aux_lem_29068 ?_⟩
  · exact (aux_sym_10.aux_eq_lem_16210 u i x).trans (by rw [← v, aux_sym_619 c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (aux_decl_38 θ).mulVecLin LinearMap.id) fx (fun a' e => show aux_decl_38 θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, aux_sym_2003, aux_sym_10.aux_eq_lem_11262, aux_sym_619 a' e, Units.val_one, one_smul]) (M.aux_sym_3800 c.2)
    have t := fx _ (d.aux_sym_741 (M.aux_sym_3800 d.aux_sym_7269.1.2.2))
    rw [d.aux_sym_9299] at t
    rw [show aux_sym_135 (x - D.y₀) = aux_sym_135 x - aux_sym_135 D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [aux_eq_lem_2452, ← sub_left_inj (a := aux_sym_135 D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = aux_decl_38 θ *ᵥ (aux_sym_135 x - aux_sym_135 D.y₀)).trans this
  · have k : P⁻¹ * (aux_decl_38 α * P) * aux_sym_2003 H u = aux_sym_2003 H u * (P⁻¹ * (aux_decl_38 α * P)) := of_complex_lem_714.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), aux_sym_10.aux_eq_lem_11489, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := aux_exists_lem_4 d.σ (V *ᵥ h_step_20693)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.aux_decl_389, aux_eq_zero_lem_194 d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.aux_decl_389, aux_eq_lem_7534 co.1, co.2, aux_sym_7014 σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : aux_decl_38 α *ᵥ P *ᵥ y = P *ᵥ y := M.aux_lem_4604 (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (aux_decl_38 α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (aux_lem_3956.2 fun φ => c _ fun x v => by
            rw [aux_eq_lem_10312, ← M.eq_of_linear_map_lem_37, ← LT.aux_sym_10566, ← complex_eq_lem_416, aux_sym_144, show B D.L _ _ = 0 from t (M.aux_lem_15541 v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have aux_sym_9222 := aux_iff_lem_1783.1 ((d.aux_decl_389.aux_decl_130 d.r).mul ((aux_lem_1208 hk).mul d.aux_decl_389)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.aux_sym_326, complex_eq_lem_502 co.1] at aux_sym_9222
      have := of_complex_lem_714.1 aux_sym_9222 i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : aux_decl_38 θ = P * aux_sym_2003 H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [aux_eq_lem_12289, aux_eq_lem_12289, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * aux_decl_38 α * P * aux_sym_2003 H u * P⁻¹ + P * aux_sym_2003 H u * P⁻¹ * aux_decl_38 α * d.r

theorem ne_zero_of_prime_lem_17 {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem aux_sym_10162 {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := aux_sym_5566.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => ne_zero_of_prime_lem_17 b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : auxDef_6781) (e : Loc p)
include w
theorem aux_lem_21176 {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (aux_sym_8840 w e).2.2.1]; exact Ideal.mem_span_singleton
theorem aux_iff_lem_148 {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← aux_lem_21176 w, map_sub, sub_eq_zero]
theorem aux_eq_lem_13674 {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.ringHomDef_149 a) = residue e.W (e.ringHomDef_149 b) :=
  (aux_iff_lem_148 w e).2 (map_sub e.ringHomDef_149 a b ▸ of_ring_hom_lem_150 e.ringHomDef_149 ((aux_iff_lem_148 w e).1 h))
theorem aux_eq_zero_lem_548 : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((aux_lem_21176 w e).2 dvd_rfl)
theorem aux_sym_4423 (k : complexDef_388) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.ringHomDef_149 t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.ringHomDef_149 d = d ∧
    ∀ d' s, e.ringHomDef_149 d' = d' → residue e.W d' = residue e.W d → s ^ 2 = aux_sym_7538 e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), aux_sym_7538 e z = s ∧
      aux_sym_7538 e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.ringHomDef_149 ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using ne_zero_of_prime_lem_17 e.v.hp.1 (aux_eq_zero_lem_548 w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.ringHomDef_149 ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := aux_lem_11062 e ((s1 ((aux_sym_7538 e).comp e.ringHomDef_149)).trans (by
    have u0 := (t.isUnit.map (aux_sym_7538 e)).ne_zero
    have u1 : aux_sym_7538 e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (aux_sym_7538 e)).ne_zero
    have aux_sym_8753 : 1 + aux_sym_7538 e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have aux_sym_7098 := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have h_step_7480 : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, h_step_7480, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (aux_sym_7098 ▸ div_ne_zero t1 t2)) ((aux_iff_lem_148 w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (aux_iff_lem_148 w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (aux_iff_lem_148 w e).2 (by simpa using o)⟩
  have aux_sym_6212 := aux_eq_lem_13674 w e o
  rw [map_mul e.ringHomDef_149, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at aux_sym_6212
  rw [map_mul, aux_sym_7098, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have aux_sym_1323 : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have aux_sym_1492 : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, aux_sym_1323, aux_sym_1492, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have aux_sym_9858 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have aux_sym_4813 : e.ringHomDef_149 z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, h_step_7480, one_mul, ← map_pow, aux_lem_11062 e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at aux_sym_6212
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at aux_sym_6212
  refine ⟨z, x * y⁻¹, ε, rfl, aux_sym_9858 _, (aux_sym_9858 _).trans n.2.2.2, aux_lem_11062 e ((aux_sym_9858 ((aux_sym_7538 e).comp e.ringHomDef_149)).trans ?_)⟩
  rw [RingHom.comp_apply, aux_sym_4813]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (aux_sym_9858 (aux_sym_7538 e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end aux_sym_6671.aux_sym_6390.aux_sym_8820
