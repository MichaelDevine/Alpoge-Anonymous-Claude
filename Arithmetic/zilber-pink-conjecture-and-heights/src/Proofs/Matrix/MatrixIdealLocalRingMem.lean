import Proofs.Matrix.MatrixIdealLocalRingDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
open aux_sym_7836 (aux_sym_3395)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L M N N' d : ℕ} {r : aux_sym_7723 e.toLoc} {𝔞 : aux_sym_7833 r N}
  {P P' Q Q' : aux_sym_3628 e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : aux_sym_5046 e.s.N A}
theorem mem_of_coprime_lem_8 (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, aux_sym_10430 D D (p ^ j) α ∧ normDef_41 M (aux_sym_4055 p α) κ ∧ aux_sym_4055 p α ∈ aux_sym_8795 D p 3) :
    κ ∈ aux_sym_8795 D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (aux_iff_lem_2089.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ aux_decl_168.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → aux_sym_5046 D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, aux_sym_3395 Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (aux_iff_lem_2089.1 (u M s)).2.2.2.2.2
    choose Z aux_sym_5944 using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • aux_sym_3395 (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show aux_sym_3395 1 + aux_sym_3395 _ = _ by
      rw [aux_sym_1308, aux_eq_lem_7136, hB, this, mul_add, aux_eq_lem_14076 (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := aux_eq_lem_13502 (p := p) (u M₀ c₀) ▸ aux_lem_17792 h3 (w M₀ c₀)
  rw [← one_mul κ, ← aux_eq_lem_12394 (u M₀ c₀), mul_assoc]
  refine aux_lem_15787 (w M₀ c₀) (aux_mem_lem_1566 h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, aux_sym_8244, -⟩ := aux_iff_lem_2089.1 (aux_lem_5129 (aux_lem_33225 (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := aux_lem_24660 (aux_iff_lem_2089.2 ⟨one_pos, g1, g2, aux_sym_8244, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (aux_eq_lem_8832 (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (aux_sym_10146 h3) (aux_eq_lem_7517 (p := p) _ _ ▸ aux_lem_15787 i (w M' s'))
  exact ⟨γ, m, aux_sym_2605.2 fun z => by
    rw [← q, aux_eq_lem_7517]
    exact (aux_lem_8454 (norm_nonneg _)).aux_sym_828 ((aux_sym_2605.1 (v M' s') z).mono (aux_sym_7175 z l)) (norm_nonneg _) (aux_lem_12701 i)
      ((aux_sym_2605.1 (v M' s') z).symm.aux_lem_16179 (aux_sym_10707 z _) (aux_lem_12701 (w M' s')))⟩
theorem aux_lem_22164 (h : AuxNs2478 e N Γ) (h' : AuxNs2478 e N' Γ') : AuxNs2478 e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem of_ring_hom_lem_133 (h : AuxNs2478 e N Γ) (τ : A →+* B) : AuxNs2478 e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem aux_lem_2884 (t : IsUnit (2 : A)) (h : Γ ∈ aux_sym_5566.G e.H ⊤ ⊤) : AuxNs2478 e 0 Γ := fun _ _ _ f =>
  ⟨_, mem_of_ring_hom_subring_lem f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem aux_lem_33337 : AuxNs2478 e 1 (aux_sym_2935 p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 aux_decl_168.ne_zero
  ⟨_, aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [eq_of_ring_hom_lem_222, aux_sym_2935, aux_sym_7836.AuxNs4060.aux_sym_9569, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (aux_sym_9586 e.toAuxStruct242 i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem of_ring_hom_lem_155 {φ : A →+* A} (h : AuxNs2478 e 1 Γ) (N : ℕ) : AuxNs2478 e N (aux_decl_495 φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact aux_lem_22164 (of_ring_hom_lem_133 i φ) h
def AuxNs2621 (e : aux_sym_6649 D 𝒞 p) : Prop := ∀ k : aux_sym_5046 e.s.N e.W, Lie.AuxNs120 e.H.L k → e.C (k.map e.W.subtype) ∈ aux_sym_5566.G e.H ⊤ ⊤ → k ∈ aux_sym_5566.G e.H ⊤ ⊤
theorem aux_sym_6495 (k : aux_sym_9184 AuxStruct224) (aut : aux_sym_5566.auxDef_11238) : aux_sym_9184 AuxNs2621 := (k.aux_decl_400 ((aux_lt_lem_938 aut).aux_decl_400 (aux_lt_lem_938 aux_sym_5566.AuxNs1677))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := aux_sym_7252 (e := e) κ.aux_sym_7314 l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.aux_sym_1573 κ.aux_sym_5994).aux_sym_105
  have w := u _ o
  have w' := u ℂ (aux_sym_7252 κ.aux_sym_7314 l j fun _ => trivial)
  rw [(v _ ⊤ (aux_sym_7252 κ.aux_sym_7314 l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (aux_sym_7252 κ.aux_sym_7314 l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (aux_lem_28096 (Λ := ⊤)).1
  have q : ∀ {δ : aux_sym_5046 e.s.N ℤ} {k k₀ : aux_sym_5046 e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (of_ring_hom_lem_48 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, mem_of_ring_hom_subring_lem j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (mem_of_ring_hom_subring_lem j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact aux_eq_lem_12856 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def aux_sym_6224 (e : aux_sym_6649 D 𝒞 p) : Prop := ∀ d (α : aux_sym_5046 D.n ℚ) y (E : AuxStruct153 e), aux_sym_10430 D D d α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → AuxNs6498.Frame e.s y E →
  ∃ g : aux_sym_5046 e.s.N ℂ, g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * aux_decl_38 α = g * E
theorem ring_hom_eq_lem_65 (r : aux_sym_7723 e.toLoc) (G : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.ringHomDef_149 ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← aux_eq_lem_6453, ← aux_eq_lem_6453, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (aux_eq_lem_13834 r) _).symm
namespace AuxStruct224
variable (κ : AuxStruct224 e)
include κ
theorem mem_of_ring_hom_lem_24 {F : Type} [CommRing F] (j : e.W →+* F) {g h : aux_sym_5046 e.s.N F} (u : g ∈ aux_sym_5566.G e.H ⊤ ⊤) (v : g * h ∈ aux_sym_5566.G e.H ⊤ ⊤) :
    h ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem mem_of_ring_hom_lem_20 {F : Type} [CommRing F] (j : e.W →+* F) {g h : aux_sym_5046 e.s.N F} (u : g ∈ aux_sym_5566.G e.H ⊤ ⊤) (v : h * g ∈ aux_sym_5566.G e.H ⊤ ⊤) :
    h ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem aux_sym_8248 (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.aux_sym_1573 κ.aux_sym_5994).map j).aux_sym_105
theorem aux_lem_911 {γ : aux_sym_5046 e.s.N e.W} {h h'} (u : h ∈ aux_sym_5566.G e.H ⊤ ⊤) (u' : h' ∈ aux_sym_5566.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : AuxNs2478 e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => aux_eq_zero_lem_1112 κ.aux_sym_5994 fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, aux_decl_168.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.aux_sym_8570 u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, mem_of_ring_hom_subring_lem (IsFractionRing.lift i) aux_sym_105 (fun _ _ => trivial) (mul_mem (κ.aux_sym_8570 u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (aux_sym_6857 : localRingRingHomDef e)
include aux_sym_6857
theorem aux_lem_8525 (u : 𝔞.b ∈ aux_sym_5566.G e.H ⊤ ⊤) : AuxNs2478 e N 𝔞.Γ ∧ AuxNs2478 e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W), auxDef_3608 e.H ⊤ k ∧ k.map constantCoeff = 1 → AuxNs2478 e 0 k := fun k h => aux_lem_2884 (κ.aux_sym_8248 C) (aux_sym_6857 _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : aux_sym_5046 e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : AuxNs2478 e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.aux_lem_911 (N := 1) w.1 (mul_mem u (aux_sym_7058 w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := aux_lem_33337 (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.mem_of_ring_hom_lem_24 f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← aux_lem_25977 (det_lem_27 b.1)]
  exact ⟨zero_add N ▸ aux_lem_22164 (n β' (h β' (by simp))) (of_ring_hom_lem_133 (κ.aux_lem_911 w.1 w'.1 t) C), aux_lem_22164 aux_lem_33337 (aux_lem_22164 (aux_lem_22164
    (of_ring_hom_lem_133 (n _ ⟨aux_lem_28887 b.1, by rw [aux_lem_25977 (det_lem_27 b.1), b.2, inv_one]⟩) _) (of_ring_hom_lem_133 g C)) (n α (h α (by simp))))⟩
theorem aux_mem_lem_419 {u v : aux_sym_5046 e.s.N e.w.V} (a : auxDef_3608 e.H ⊤ u) (b : auxDef_3608 e.H ⊤ v) (c : aux_sym_5566.idealDef_9 (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ aux_sym_5566.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (det_lem_27 b), Matrix.map_mul]
  refine mul_mem (mem_of_ring_hom_subring_lem _ (κ.aux_sym_8248 e.ι) (fun _ _ => trivial) (aux_sym_6857 _ e.ι _ (aux_lem_31527 a (aux_lem_28887 b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (det_lem_27 b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end AuxStruct224
theorem aux_eq_lem_9641 (κ : AuxStruct224 e) {g b h : aux_sym_5046 e.s.N e.K} (u : g ∈ aux_sym_5566.G e.H ⊤ ⊤) (N : ℕ) :
    e.aux_sym_6220 (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.aux_sym_6220 b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.aux_sym_6220, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.aux_sym_8570 (aux_sym_7058 u)).2.1, mul_one, mul_assoc, Loc.aux_sym_6220]
theorem aux_lem_12185 {a : AuxStruct121 e.w 𝒞 e.s L} {x h k} (w : aux_decl_752 a P x h k) (g) : aux_decl_752 a (P.aux_sym_53 g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, aux_lem_207 _ g, Matrix.mul_assoc]⟩
theorem aux_eq_lem_7234 (κ : AuxStruct224 e) (aux_sym_847 : auxDef_13529 (rfl : auxDef_996 = aux_sym_9184 _) e) (s : 𝔞.AuxStruct23 P Q) {g} (u : g ∈ aux_sym_5566.G e.H ⊤ ⊤) :
    ∃ 𝔟 : aux_sym_7833 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AuxStruct23 (P.aux_sym_53 g) (Q.aux_sym_53 g) := by
  have w : ∀ h G, e.aux_sym_7879 ⊤ 𝔞.b h G → e.aux_sym_7879 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (aux_eq_lem_9641 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, aux_sym_2504 P h 𝔞.b → aux_sym_2504 (P.aux_sym_53 g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (aux_sym_847.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (aux_eq_lem_9641 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, aux_sym_8244, aux_sym_10718, z, k, z', k', aux_sym_1654, aux_sym_4651, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', aux_lem_30535 t g, aux_lem_30535 t' g, g1, g2, aux_sym_8244, aux_sym_10718, z, k, z', k', aux_sym_1654, aux_sym_4651, ⟨T.1, aux_lem_12185 T.2 g⟩,
    ⟨T'.1, (aux_eq_lem_9641 κ u N).symm ▸ aux_lem_12185 T'.2 g⟩, l⟩

end aux_sym_6671.aux_sym_4504.X
