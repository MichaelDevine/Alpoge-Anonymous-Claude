import Proofs.Matrix.MatrixDetIdealEq6
import Proofs.Padic.PadicMatrixZmodIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_8820
open aux_sym_7836 (AuxNs4060)
open aux_sym_5566.aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79)
open LT.A (aux_sym_5908)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {H : AuxNs4060 D.n l} {P : aux_sym_5046 D.n ℂ}

theorem aux_sym_7594 (m : aux_sym_6412 D 𝔱 H P) : ∃ ρ : aux_sym_5908 →* aux_sym_5046 l ℤ, (∀ σ : aux_sym_5908, aux_sym_9454 H H (P⁻¹ * P.map σ) (ρ σ)) ∧ ∀ σ k, ρ σ k ∈ Set.range H.wt := by
  choose s hs using m.σ.base.1
  choose V hV using fun σ => (m.sj σ).aux_sym_5312
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have r : ∀ (σ : aux_sym_5908) k, ∃ j, ∀ V, aux_sym_9454 H H (P⁻¹ * P.map σ) V → H.wt j = V k := fun σ k => ((m.sj σ).row (s k)).imp fun j h V w => by
    rw [w _ _ h, hs, single_one_vecMul]; rfl
  have q : ∀ (σ : aux_sym_5908) V', aux_sym_9454 H H (P⁻¹ * P.map σ) V' → V σ = V' := fun σ V' w => funext fun k =>
    let ⟨_, h⟩ := r σ k; (h _ (hV σ)).symm.trans (h _ w)
  refine ⟨⟨⟨V, q 1 1 fun i j h => ?_⟩, fun σ τ => q _ _ fun i j h => ?_⟩, hV, fun σ k => (r σ k).imp fun j h => h _ (hV σ)⟩
  · rw [show P.map (1 : aux_sym_5908) = P from rfl, nonsing_inv_mul _ u] at h
    rw [vecMul_one, not_not.1 fun z => h (one_apply_ne z)]
  · rw [show P.map (σ * τ : aux_sym_5908) = (P.map τ).map σ from rfl, ← mul_nonsing_inv_cancel_left P (P.map τ) u, Matrix.map_mul,
      ← mul_assoc, mul_apply] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hV τ a j fun z => right_ne_zero_of_mul h ((congrArg σ z).trans (map_zero σ)), hV σ i a (left_ne_zero_of_mul h), vecMul_vecMul]
theorem aux_sym_2888 {S : Set (Fin l → ℤ)} (aux_sym_5059 : S.Finite) (ρ : aux_sym_5908 →* aux_sym_5046 l ℤ) (r : ∀ σ k, ρ σ k ∈ S) (φ : A →+* A) (j : A →+* ℂ) {q : A}
    (c : ∀ w, φ w = w → ∃ m : ℤ, q ∣ w - m) (un : ∀ a b, IsUnit b → q ∣ a - b → IsUnit a) {t : Fin l → A} (aux_sym_8806 : ∀ k, φ (t k) = t k)
    (ac : ∀ σ, (ρ σ).map (Int.castRingHom ℂ) *ᵥ ((σ.toRingHom.comp j) ∘ t) = j ∘ t)
    (sp : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → IsUnit (Int.castRingHom A ∘ v ⬝ᵥ t - Int.castRingHom A ∘ v' ⬝ᵥ t)) (ν : Fin l → ℤ) {z : Aˣ}
    (e : φ z = z) : ∃ u : Fin l → Aˣ, (∀ w, φ (aux_sym_78 u w) = aux_sym_78 u w) ∧ (∀ (σ : aux_sym_5908) w, σ (j (aux_sym_78 u (w ᵥ* ρ σ))) = j (aux_sym_78 u w)) ∧
      ∀ w, q ∣ (aux_sym_78 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧ ((∀ σ, (w ᵥ* ρ σ) ⬝ᵥ ν = 0) → aux_sym_78 u w = 1) := by
  classical
  let Γ := ρ.toHomUnits.range
  have h_step_35053 : ∀ (γ : Γ) k, γ.1.1 k ∈ S := fun ⟨_, σ, h⟩ k => h ▸ r σ k
  have := aux_sym_5059.to_subtype
  have : Finite Γ := .of_injective (fun γ k => (⟨_, h_step_35053 γ k⟩ : S)) fun a b h =>
    Subtype.ext (Units.ext (funext fun k => congrArg Subtype.val (congrFun h k)))
  have := Fintype.ofFinite Γ
  let rr : aux_sym_5908 →* Γ := ρ.toHomUnits.rangeRestrict
  let ev := Pi.evalRingHom fun _ : Γ => A
  let R : Subring (Γ → A) := (⨅ γ, (φ.comp (ev γ)).eqLocus (ev γ)) ⊓
    ⨅ (σ : aux_sym_5908) (γ), ((σ.toRingHom.comp j).comp (ev γ)).eqLocus (j.comp (ev (rr σ * γ)))
  have aux_sym_6506 : ∀ β, β ∈ R ↔ (∀ γ, φ (β γ) = β γ) ∧ ∀ (σ : aux_sym_5908) γ, σ (j (β γ)) = j (β (rr σ * γ)) := fun β => by
    simp only [R, Subring.mem_inf, Subring.mem_iInf]; rfl
  have mv : ∀ {B : Type} [CommRing B] (f : A →+* B) (M : aux_sym_5046 l ℤ) k, f ((M.map (Int.castRingHom A) *ᵥ t) k) =
      (M.map (Int.castRingHom B) *ᵥ (f ∘ t)) k := fun f M k => by simp [mulVec, dotProduct]
  obtain ⟨β, b, aux_sym_8407, aux_sym_6691⟩ := aux_decl_760 1 φ R q c (fun β b => ((aux_sym_6506 β).1 b).1) (fun γ g => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h : (1⁻¹ : Γ).1.1 = γ⁻¹.1.1 => g (inv_injective (Subtype.ext (Units.ext h))).symm
    refine ⟨fun γ => (γ⁻¹.1.1.map (Int.castRingHom A) *ᵥ t) k, (aux_sym_6506 _).2 ⟨fun γ => ?_, fun σ γ => ?_⟩, sp _ (h_step_35053 _ k) _ (h_step_35053 _ k) hk⟩
    · rw [mv, show φ ∘ t = t from funext aux_sym_8806]
    · refine (mv (σ.toRingHom.comp j) _ k).trans ?_
      rw [mv, ← ac σ, mulVec_mulVec, ← Matrix.map_mul, show γ⁻¹ = (rr σ * γ)⁻¹ * rr σ by group]; rfl) e
  obtain ⟨f1, f2⟩ := (aux_sym_6506 β).1 b
  choose U hU using fun γ => show IsUnit (β γ) from if g : γ = 1 then un _ _ z.isUnit (g ▸ aux_sym_8407) else un _ _ isUnit_one (aux_sym_6691 γ g)
  have aux_sym_1945 : ∀ w, aux_sym_78 (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w = ∏ γ, U γ ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν) := fun w => by
    simp only [← dotProduct_mulVec, ← aux_sym_5566.aux_sym_10.aux_eq_lem_4168, aux_sym_78, ← Finset.prod_zpow]; exact Finset.prod_comm
  have mp : ∀ {B : Type} [CommRing B] (f : A →+* B) w, f (aux_sym_78 (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w) =
      (∏ γ, Units.map f.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)).1 := fun f w => by
    simp only [aux_sym_1945, ← map_zpow, ← map_prod]; rfl
  obtain rfl : (fun γ => (U γ).1) = β := funext hU
  refine ⟨_, fun w => (mp φ w).trans ?_, fun σ w => (mp (σ.toRingHom.comp j) _).trans ?_, fun w => ⟨?_, fun h => ?_⟩⟩
  · rw [aux_sym_1945]; exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg (· ^ _) (Units.ext (f1 γ)))
  · rw [mp, ← Equiv.prod_comp (Equiv.mulLeft (rr σ)) fun γ => Units.map j.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)]
    exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg₂ (· ^ ·) (Units.ext (f2 σ γ)) (by rw [vecMul_vecMul]; rfl))
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, mp, Finset.prod_eq_single 1 (fun γ _ g => by
      rw [show Units.map _ (U γ) = 1 from Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (aux_sym_6691 γ g))), _root_.one_zpow])
      (by simp), show Units.map _ (U 1) = Units.map (Ideal.Quotient.mk _).toMonoidHom z from
        Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 aux_sym_8407)), ← map_zpow, show w ᵥ* (1 : Γ).1.1 = w from vecMul_one w]
    rfl
  · rw [aux_sym_1945]; exact Finset.prod_eq_one fun ⟨_, σ, g⟩ _ => by subst g; exact (congrArg _ (h σ)).trans (zpow_zero _)
theorem eq_of_ring_hom_lem_253 {N : ℕ} {H : AuxNs4060 N l} (f : A →+* B) (u : Fin l → Aˣ) : (aux_sym_2003 H u).map f = aux_sym_2003 H fun k => Units.map f.toMonoidHom (u k) := by
  rw [aux_sym_2003, aux_sym_2003, diagonal_map (map_zero f)]
  exact congrArg _ (funext fun i => by simp only [aux_sym_78, ← map_zpow, ← map_prod]; rfl)

theorem aux_sym_2804 (w : auxDef_6781) (aux_sym_5355 : auxDef_6029) (pp : primeComplexDef_6) (ap : AuxNs3054) : AuxNs6120 := fun D C g s => by
  obtain ⟨c, c0, ap⟩ := ap D C g s
  have m := aux_sym_5355 D C g
  obtain ⟨c', -, aux_sym_9587⟩ := m.σ.aux_sym_9587
  refine ⟨c + c' + 2, by omega, fun p _ e eg o ν z k aux_sym_403 => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, aux_sym_6480⟩ := ap p e eg (by omega)
  subst eg
  change aux_sym_6412 D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, aux_sym_5312, r⟩ := aux_sym_7594 m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := aux_sym_228 w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.aux_sym_303 fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, aux_sym_2778, y2, -, h_step_28263⟩ := aux_sym_5566.aux_sym_8465.aux_decl_305 (H := e.H₀)
    (aux_sym_9587 c' le_rfl _ (of_prime_lem_152 h.hp (by omega) (aux_sym_211 (of_ring_hom_lem_216 e.ringHomDef_149 (w.2 p e.toLoc).2.1.1 h.aux_sym_7045).1))).1
  obtain ⟨a, x, aux_sym_3354, hx⟩ := aux_sym_6480 {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).aux_sym_4381 q, (m.sj σ).aux_ne_zero_lem_383 q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have aux_sym_741 : ∀ f : e.W →+* ℂ, f ∘ x ∈ aux_sym_8497 e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, aux_decl_274 e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (aux_eq_lem_10227 f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = aux_decl_274 e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := aux_lem_11460 m.σ (aux_sym_741 f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := aux_sym_2888 (Set.finite_range _) ρ r e.ringHomDef_149 (aux_sym_5827 e.toLoc) (fun x => ((aux_lem_27561 w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (aux_eq_lem_10227 e.ringHomDef_149 x) _ _).symm.trans (by
      rw [show e.ringHomDef_149 ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (aux_sym_5827 e.toLoc)) j).trans ((m.sj σ).aux_sym_6188 (aux_sym_741 _) q)
      rw [aux_sym_5312 σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (aux_sym_5827 e.toLoc) ∘ x) =
        e.P₀ *ᵥ (aux_sym_5827 e.toLoc ∘ x) from
        (aux_eq_lem_1058 σ.toRingHom e.P₀ (aux_sym_5827 e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) aux_sym_3354.symm).trans (.trans (funext fun i => by
          simp [aux_sym_135, aux_sym_8218]) aux_sym_3354)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (aux_eq_lem_10227 (H := e.H₀) (Subring.subtype _) y) i i
        rw [aux_sym_2778, map_apply, diagonal_apply_eq] at this
        rw [aux_injective_lem_269 _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.aux_sym_6328, sum_eq_lem_148]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((h_step_28263 i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν aux_sym_403
  have h_step_46098 : ∀ v, (P * aux_sym_2003 e.H₀ v * P').map (aux_sym_5827 e.toLoc) = e.P₀ * (aux_sym_2003 e.H₀ v).map (aux_sym_5827 e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, aux_sym_9222⟩ := pp D p e.w ((P * aux_sym_2003 e.H₀ v * P').map (aux_sym_5827 e.toLoc)) ((P * aux_sym_2003 e.H₀ v⁻¹ * P').map (aux_sym_5827 e.toLoc)) D.y₀
    m.aux_sym_7269.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [h_step_46098, eq_of_ring_hom_lem_253, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, aux_sym_5566.aux_sym_10.aux_lem_24200, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [h_step_46098, h_step_46098, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, aux_sym_5566.aux_sym_10.aux_eq_lem_13438, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [h_step_46098]
      refine aux_lem_22552 u σ.toRingHom ?_
      rw [aux_sym_2003, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact of_complex_lem_714.2 fun i j q => by rw [aux_sym_5312 σ i j q]; exact v2 σ _)
    (by
      have := (m.aux_sym_1814 (e.P₀⁻¹ *ᵥ aux_sym_135 D.y₀)).1 (by
        rw [pi]; exact L.aux_lem_3956.2 fun φ => L.aux_lem_33201.1 m.aux_sym_7269.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [h_step_46098, eq_of_ring_hom_lem_253, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [aux_sym_2003, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, aux_sym_5566.aux_sym_10.aux_eq_lem_6508, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, aux_sym_9222, by rw [t1, h_step_46098, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => aux_sym_5566.aux_sym_10.aux_eq_lem_6988 v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (aux_sym_5312 σ)⟩⟩
theorem eq_of_ring_hom_lem_277 {φ : A →+* A} {u : Fin l → Aˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (aux_sym_78 u w) = aux_sym_78 u w :=
  congrArg Units.val (aux_sym_5566.aux_sym_10.aux_sym_4035 (S := (Units.map φ.toMonoidHom).eqLocus (.id _)) (fun k => Units.ext (h k)) w)
theorem of_ring_hom_complex_lem_48 {V : ValuationSubring ℂ} {ι : A →+* V} (h : AuxNs254 p ι) {z : Aˣ} (e : z.1 = 2) {a b : ℤ} (d : a - b ≠ 0)
    (o : 2 ^ (a - b).natAbs < p) : IsUnit ((z ^ a).1 - (z ^ b).1) := by
  wlog g : b ≤ a generalizing a b
  · exact IsUnit.sub_iff.1 (this (a := b) (b := a) (by omega) (by rwa [← Int.natAbs_neg, neg_sub]) (by omega))
  obtain ⟨r, rfl⟩ := Int.le.dest g
  rw [add_sub_cancel_left] at d o
  rw [_root_.zpow_add, Units.val_mul, ← mul_sub_one, zpow_natCast, Units.val_pow_eq_pow_val, e]
  have : (1 : ℤ) < 2 ^ r := one_lt_pow₀ one_lt_two (by omega)
  have o : (2 : ℤ) ^ r < p := by exact_mod_cast o
  exact (Units.isUnit _).mul (by simpa using h.int (m := 2 ^ r - 1) fun t => by have := Int.le_of_dvd (by omega) t; omega)

theorem aux_lem_30626 : auxDef_3771 := fun w aux_sym_5355 aux_sym_10648 D C g s => by
  obtain ⟨c, c0, aux_sym_10648⟩ := aux_sym_10648 D C g s
  have m := aux_sym_5355 D C g
  obtain ⟨ν₁, h₁⟩ := aux_sym_5566.gen (fun s : {s : Fin g.s.N × Fin g.s.N // g.H.wt s.1 ≠ g.H.wt s.2} => g.H.wt s.1.1 - g.H.wt s.1.2)
    fun s => sub_ne_zero.2 s.2
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by omega, fun p _ e eg o F aux_sym_4369 => ?_⟩
  replace aux_sym_10648 := aux_sym_10648 p e eg (by omega)
  subst eg
  change aux_sym_6412 D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := aux_sym_228 w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), aux_sym_4323 e (a * b) = aux_sym_4323 e a * aux_sym_4323 e b :=
    fun a b => Matrix.map_mul (f := aux_sym_5827 e.toLoc)
  have q : AuxNs1334 e.H e.H₀ (aux_sym_4323 e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, aux_sym_4369.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := aux_sym_4369.sec
      exact ⟨(e.P₀⁻¹ * aux_sym_4323 e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (aux_sym_5827 e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (aux_sym_8497 e.H).comap (aux_sym_4323 e F).mulVecLin)).2 ?_
        (L.aux_sym_4674.2 (L.aux_lem_3956.1 ((m.aux_sym_1814 x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = aux_sym_135 (aux_sym_8218 a)) (aux_sym_4369.fr.2.2 a b)⟩
  obtain ⟨V, aux_sym_5312⟩ := q.aux_sym_5312
  have one : ∀ k ν (z : e.Wˣ), e.ringHomDef_149 z = z → ∃ θ v, (∀ k, e.ringHomDef_149 (v k).1 = v k) ∧ AuxStruct26 D p θ ∧ aux_sym_79 θ D.y₀ = D.y₀ ∧
      aux_sym_4323 e F * aux_decl_38 θ = aux_sym_4323 e (aux_sym_2003 e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (aux_sym_78 v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift aux_sym_5312 ν
    obtain ⟨θ, v, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_10648 ν z k f
    refine ⟨θ, fun k => aux_sym_78 v (V k), fun k => eq_of_ring_hom_lem_277 aux_sym_6438 _, a1, a2, ?_, fun i => by rw [eq_of_matrix_lem_849, dotProduct_mulVec]; exact (aux_sym_6135 _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (aux_decl_38 θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show aux_sym_4323 e (aux_sym_2003 e.H₀ v) = _ from eq_of_ring_hom_lem_253 (aux_sym_5827 e.toLoc) v, show aux_sym_4323 e (aux_sym_2003 e.H fun k => aux_sym_78 v (V k)) = _ from eq_of_ring_hom_lem_253 (aux_sym_5827 e.toLoc) _,
      aux_sym_5312.aux_sym_2003, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [aux_sym_78, map_prod, map_zpow]
  have aux_sym_3795 : ∀ v, (∀ k, e.ringHomDef_149 (v k).1 = v k) → aux_sym_2003 e.H v ∈ aux_sym_10331 e := fun v f => ⟨aux_sym_5566.aux_sym_10.aux_sym_5469.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (eq_of_ring_hom_lem_253 _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := aux_sym_5566.aux_sym_10.aux_sym_5469.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ aux_sym_10331 e, AuxStruct26 D p θ ∧ aux_sym_79 θ D.y₀ = D.y₀ ∧ aux_sym_4323 e F * aux_decl_38 θ = aux_sym_4323 e (t' * F) ∧
      aux_sym_7783 p k t' (aux_sym_2003 e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ ⟨θ', t', aux_sym_8407, ⟨d', aux_sym_6691, aux_sym_5404⟩, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 aux_sym_8407.1, by rw [Matrix.map_mul, a1.2, aux_sym_8407.2]⟩, ⟨_, a2.mul_left aux_sym_6691, K.aux_lem_5129 a3 aux_sym_5404⟩,
          by rw [aux_lem_12298, aux_sym_9087, aux_sym_6438], by rw [K.aux_eq_lem_12289, ← Matrix.mul_assoc, aux_sym_6135, cm, Matrix.mul_assoc, aux_sym_7089, ← cm, Matrix.mul_assoc],
          aux_sym_5566.aux_sym_10.aux_sym_1641 v v' ▸ aux_lem_31598 aux_sym_1912 aux_sym_4226⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, aux_sym_3795 v a1, a2, a3, aux_sym_6438, fun i j => by
        rw [aux_sym_2003, aux_sym_2003, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [aux_sym_78] using aux_sym_6135 i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := one k (Pi.single r 1) (v r) (by
      simpa [aux_sym_2003, hi, aux_sym_5566.aux_sym_10.aux_eq_lem_6988] using congrFun₂ b i i)
    exact ⟨θ, _, aux_sym_3795 v' a1, a2, a3, aux_sym_6438, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], aux_sym_2003, aux_sym_2003, diagonal_sub, diagonal_apply, aux_sym_5566.aux_sym_10.aux_eq_lem_4168]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (aux_sym_6135 i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => aux_sym_78 v (e.H.wt i), ⟨a2, a3, aux_sym_4369.fr.1, aux_sym_6438.trans (cm _ _), fun i j b => h.aux_sym_303 fun t => (h.mem _).1 ?_
    ((of_ring_hom_complex_lem_48 h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, aux_sym_5566.aux_sym_10.aux_eq_lem_6508],
    fun i => ⟨i, eq_of_ring_hom_lem_277 a1 _, rfl⟩⟩, fun i => eq_of_ring_hom_lem_277 a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (aux_sym_6135 i).sub (aux_sym_6135 j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))

end aux_sym_6671.aux_sym_6390.AuxNs4163
