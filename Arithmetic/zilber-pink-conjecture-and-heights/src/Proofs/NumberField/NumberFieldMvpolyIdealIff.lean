import Proofs.NumberField.NumberFieldMvpolyPowerSeries6
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs6655
open NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N p : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {v : aux_sym_360 p} {y : aux_sym_3583 D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem aux_iff_lem_1976 {h} : aux_sym_3254 v C h y ↔ ∃ i, ∃ c : AuxStruct76 v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem aux_sym_8515 (c : AuxStruct76 v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.AuxNs5052 H N)
include A
theorem aux_lem_29088 (k : ∀ a, (κ a : ℂ) = (a : K)) (c : AuxStruct76 v C i y) (G) :
    W.aux_sym_9184 y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.aux_lem_10138 c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.aux_lem_22957 c.1 c.2.1 l)
theorem aux_sym_7649 (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.aux_sym_9409 (S := aux_sym_7481 _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => aux_le_lem_1737 _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => aux_le_lem_1737 _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := aux_sym_5556 W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.aux_sym_1398 j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.aux_sym_9409 (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.aux_mem_lem_1720 j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.AuxNs635 N v)
include P
theorem aux_sym_4418 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_5928 : auxDef_10081) (aux_sym_8248 : complexDef_643) (sat : auxDef_6004) {r m₀ c} (de : AuxNs235 v C r m₀ c ⊤) : ∀ a ∈ W.auxDef_38 v 3, ∀ i f, AuxStruct9 a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, aux_sym_3254 v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ aux_sym_3308
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (aux_sym_9897 hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ aux_sym_3308.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.aux_sym_8744.2.2
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_5928 _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => aux_sym_4369 A aux_sym_3403 δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (aux_sym_8248 _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.aux_sym_8744 _ (mt mem_span_singleton.2 aux_sym_8407)
  replace t : W.aux_sym_3628 y₁ (aux_sym_5049 v (x.comp δ.φ)) := t.aux_sym_81 δ.aux_sym_8942.le
  obtain ⟨d, G, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_7649 A b
  have aux_sym_4640 : ∀ a, (((x.comp δ.φ).comp (aux_sym_5270 A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).aux_lem_361 (A.aux_lem_10138 t.aux_sym_208 a)
  generalize (x.comp δ.φ).comp (aux_sym_5270 A _) = κ at aux_sym_4640
  have aux_sym_2124 : ∀ y (ε : W.S δ.j →+* v.V) (t : W.aux_sym_3628 y (aux_sym_5049 v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.aux_sym_78 t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).aux_lem_361 (aux_sym_9490 ▸ aux_lem_29088 A aux_sym_4640 (A.aux_sym_78 t) _))
  obtain ⟨i₀, c₀, u₀⟩ := aux_iff_lem_1976.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (aux_sym_2416.map κ))
    ⟨y₀, ⟨c₀.1, L.aux_lem_29828⟩, aux_iff_lem_1976.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, aux_sym_8515 c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.aux_sym_208, L.aux_lem_29828⟩, aux_iff_lem_1976.2 ⟨_, A.aux_sym_78 t, by
      rw [map_mul, map_pow, eval_X, aux_sym_8515 (A.aux_sym_78 t), one_pow, one_mul, eval_map, ← aux_sym_2124 _ _ t, map_mul]
      exact (aux_sym_3055.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := aux_iff_lem_1976.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, aux_sym_8753⟩ := u'
  have aux_sym_1850 : ∀ a (z : v.V), IsUnit z → W.aux_sym_9184 (aux_sym_79 α c) a z → a⁻¹ ∈ W.aux_sym_5849 (aux_sym_79 α c) v.V.toSubring := fun a z u e => (aux_iff_lem_1181 c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.aux_decl_130 e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := ring_hom_exists_lem v fun _ m => (aux_iff_lem_1181 c₂.1).1 (A.aux_le_lem_2897 aux_lem_5485 ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (aux_iff_lem_1181 c₂.1).2 ⟨_, (κ a).2, (aux_sym_4640 a).symm ▸ A.aux_lem_10138 c₂.1 a⟩) (aux_sym_1850 _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.aux_sym_9409.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (aux_lem_28543 c₂.1 N))
    (fun l => (aux_iff_lem_1181 c₂.1).2 ⟨_, c₂.2.2.1 l, A.aux_lem_22957 c₂.1 c₂.2.1 l⟩)
    (aux_sym_1850 _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ aux_sym_8753)) (aux_lem_29088 A aux_sym_4640 c₂ _)) (A.aux_eq_lem_11434.ge m))
  have c₃ := A.aux_sym_78 t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have aux_sym_1945 := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (aux_sym_8515 c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [aux_sym_2124 _ ε t', funext sc, aux_sym_9897 aux_sym_2416]; exact (aux_sym_1945.pow d).mul aux_sym_8753
  obtain ⟨z, e, -⟩ := aux_sym_6691 _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((aux_sym_1945.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (aux_sym_1305 A _) _ _ fun l => (Subtype.ext ((t' _).aux_lem_361
    (A.aux_lem_22957 c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem aux_sym_9575 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_7045 : auxDef_13510) (aux_sym_5928 : auxDef_10081) (aux_sym_8248 : complexDef_643) (sat : auxDef_6004) : AuxNs4347 := fun D C s K W _ H N A p _ v P T o m e r m₀ c aux_sym_3262 aux_sym_6786 de aux_sym_6690 =>
  ⟨aux_sym_4418 A P aux_sym_3403 aux_sym_5928 aux_sym_8248 sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on aux_sym_1771
  obtain ⟨τ', t1, t2⟩ := aux_sym_3262 y τ aux_sym_1771.2.2.1
  have t : W.aux_sym_3628 (o.pr y) (aux_sym_5049 v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.aux_sym_81 δ.aux_sym_8942.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have aux_sym_403 : ∀ l, θ (aux_sym_1305 A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.aux_sym_78 t).2.1).2 1 l (inclusion t.le (aux_sym_1305 A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have aux_sym_5923 : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, aux_sym_6690 y I τ aux_sym_1771 l d⟩, rfl⟩
  obtain ⟨⟨aux_sym_529, χ, m1, aux_sym_1112⟩, -, aux_sym_6077, -⟩ := aux_sym_1771
  obtain ⟨l₀, aux_sym_9946⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.aux_sym_9719.1.ne' ((m.aux_sym_9719.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := aux_sym_6786 l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, aux_sym_529 i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_176, Finsupp.prod] using aux_sym_1112)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 aux_sym_9946)).1 (IsUnit.prod_iff.1 u _ aux_sym_9946)
  rw [show (⟨_, aux_sym_529 (e l₀)⟩ : v.V) = x (ι (δ.φ (aux_sym_1305 A _ l₀))) * ⟨_, aux_sym_529 _⟩ from Subtype.ext ((aux_sym_6077 _).symm.trans
    ((congrArg constantCoeff (aux_sym_403 l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (aux_sym_6077 _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have aux_sym_5336 : ∀ a, W.κ a ∈ Y := fun a => ⟨aux_sym_5270 A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (of_complex_lem_202 (of_ring_hom_lem_144 (θ.comp (aux_sym_5270 A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have aux_sym_5555 : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨aux_sym_1305 A _ l, mem_of_ring_hom_lem_25 Subtype.val_injective (aux_sym_5923 _) w
    ((aux_sym_6077 _).symm ▸ congrArg Subtype.val hw) ((aux_sym_403 l).symm ▸ aux_sym_5923 _), rfl⟩
  have aux_sym_3657 : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, mem_of_ring_hom_lem_25 Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, aux_sym_8753⟩ := (A.aux_sym_9409 (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := aux_lem_2414 μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.aux_sym_9409.2 ⟨⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657 _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      aux_sym_3657 _ (aux_lem_80 aux_sym_5336 aux_sym_5555 _) (A.gen _).2.1 aux_sym_8753⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := ring_hom_eq_lem_18 (aux_sym_4369 A aux_sym_3403 δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up aux_sym_7045 h Θ (by rw [aux_sym_1951, ← map_natCast MvPowerSeries.C]; exact aux_sym_4504.aux_sym_5200.ideal_lem_39 P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up aux_sym_7045 h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (aux_sym_1305 A _ l) = θ (aux_sym_1305 A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← aux_sym_403 l, ← aux_sym_403 j, q' l, q' j]; ring⟩⟩

end aux_sym_6671.aux_sym_2206.AuxNs6655
