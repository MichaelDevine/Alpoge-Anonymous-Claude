import Proofs.NumberField.NumberFieldMatrixTrace
import Proofs.NumberField.NumberFieldPolyMatrixNeZero4
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe4
import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe3

namespace AuxNs4304

open SchemeGaloisNs NumberField Module Height AuxNs5712
open scoped IntermediateField

def auxDef_10994 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def auxDef_2691 (n : ℕ) : ℕ := auxDef_10994 n + (n.factorial ^ ((auxDef_10994 n ^ auxDef_10994 n + 1) *
  (2 * (auxDef_10994 n ^ auxDef_10994 n) ^ 2)) * 2 ^ auxDef_10994 n + 2) ^ auxDef_10994 n

variable {n : ℕ} {K : AuxStruct297} [NumberField K] {G : Type} [Monoid G] [Fintype G] {ρ : AuxNs181 K →* G}

theorem number_field_finrank_iff_of_finset_lem_2 (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset aux_sym_4014, ∀ s : AuxNs181 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : AuxStruct297) (_ : NumberField L), finrank ℚ L ≤ auxDef_10994 n ∧ ∀ s : AuxNs181 K, (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : AuxNs181 K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp [mul_assoc]) }
  have one (s : AuxNs181 K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, aux_sym_5944⟩ := h
  obtain ⟨L, _, -, d, k⟩ := number_field_finrank_iff_of_finset_lem (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (aux_sym_5944 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem number_field_finrank_le_of_finset_lem_4 (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset aux_sym_4014, ∀ s : AuxNs181 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : AuxNs5604 K) (E : AuxNs79 w) (s : AuxNs181 K), n < E.p → ringHomPrimeNormDef_7 E.e 1 s.1 → ρ s = 1) :
    ∃ (L : AuxStruct297) (_ : NumberField L) (a : L), finrank ℚ L ≤ auxDef_2691 n ∧ mulHeight₁ a ≤ auxDef_2691 n ∧
      ∀ s t : AuxNs181 K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := number_field_finrank_iff_of_finset_lem_2 hK.1 hG h
  have D := le_of_number_field_finrank_lem_16 d n.factorial_ne_zero fun p hp m => hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine of_prime_lem_75 (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ => (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : aux_sym_4014) = p by simp, map_natCast, AuxNs1944.AuxNs5077.norm_iff_lem_26] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := aux_sym_9224.AuxNs3433.aux_lem_41 d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (aux_sym_9224.finrank_le_of_ring_hom_complex_lem_4 i (by exact_mod_cast Nat.succ_pos _) c).trans ?_, fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L aux_sym_4014)).toRatAlgHom = (algebraMap L aux_sym_4014).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩, mul_one]

theorem aux_lem_7448 : numberFieldFinrankComputableDef_6 := by
  classical
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  have hD : Computable auxDef_10994 := by
    unfold auxDef_10994
    fun_prop
  have hH : Computable auxDef_2691 := by
    unfold auxDef_2691
    fun_prop
  refine ⟨fun n => W (auxDef_2691 n) * n ^ W (auxDef_2691 n), by fun_prop, fun n K _ G _ _ hK hG => ?_⟩
  obtain ⟨Z, c, m⟩ := finset_sum_lem_13 (listDef_27 ((auxDef_2691 n * auxDef_2691 n) ^ auxDef_2691 n *
    2 ^ auxDef_2691 n * auxDef_2691 n ^ auxDef_2691 n) (auxDef_2691 n + 1))
  rw [← e] at c
  let ι : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : AuxNs181 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : AuxNs181 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := number_field_finrank_le_of_finset_lem_4 hK hG h u
  have mem (s : AuxNs181 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := ne_zero_of_finrank_ring_hom_lem (ι.comp (s.1.toRingHom.comp (algebraMap L aux_sym_4014))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : AuxNs181 K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : AuxNs181 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_step_5260⟩ := q' s
  rw [z₂, h_step_5260, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

end AuxNs4304
