import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Valuation.ValuationMvpolySubmoduleLe2
import Proofs.MvPolynomial.MvpolyMatrixIdealMem
set_option autoImplicit false

open MvPolynomial NumberField aux_sym_4033
namespace aux_sym_7646.E
open aux_sym_9532 AuxNs3298

theorem aux_sym_9532.aux_sym_216 (o : AuxStruct3) (fs : ringHomDef_79) {N n d a b k e' : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] [Fintype J] (j : A →+* K) (φ : K →+* L) (inj : Function.Injective j)
    {D : A} (aux_sym_1531 : D ≠ 0) {G : J → aux_sym_123 N A} {γ : aux_decl_973 N n a L} {Z : Set L} (nN : n + 1 ≤ N) (hG : ∀ t, (G t).IsHomogeneous d) (aux_sym_5944 : ∀ t ∈ Z, ∃ x, φ.comp j x = φ.comp j D * t)
    (aux_sym_3081 : sumDef_141 Z n a b k e' (aux_sym_10091 (φ.comp j) G) γ) (pc : matrixEvalDef Z k (aux_sym_10091 (φ.comp j) G)) (O : ValuationSubring K) (hO : ∀ c, j c ∈ O) : aux_sym_7087 n a b O (j D ^ 2) (aux_decl_279 (gen (aux_sym_10091 j G))) := by
  have ii : Function.Injective (φ.comp j) := φ.injective.comp inj
  have d0 : j D ≠ 0 := (map_ne_zero_iff j inj).2 aux_sym_1531
  have aux_sym_1749 : aux_sym_10091 φ (aux_sym_10091 j G) = aux_sym_10091 (φ.comp j) G := funext fun t => map_map j φ (G t)
  have aux_sym_6198 : ∀ (k : Type) [Field k] (χ : K →+* k) (x : Fin N → k), aux_sym_7508 (aux_decl_279 (gen (aux_sym_10091 j G))) χ x ↔ x ≠ 0 ∧ ∀ t, eval₂ (χ.comp j) x (G t) = 0 := fun k _ χ x =>
    ((o.sat N K (gen (aux_sym_10091 j G))).2.2.2.1 k χ x).1.trans (((o.gen N K J (aux_sym_10091 j G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun t => (eval₂_map j x χ (G t)).congr_left)))
  obtain ⟨-, γ₀, aux_sym_6713, can⟩ := (fs N n d a b k e' K L J φ Z (aux_sym_10091 j G) φ.injective (fun t m => by
    obtain ⟨x, h⟩ := aux_sym_5944 t m
    refine ⟨j x / j D, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero φ).2 d0), mul_comm]
    exact h) fun t => (hG t).map j).2 γ nN (by rw [aux_sym_1749]; exact aux_sym_3081)
  choose γ₁ g1 using fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => aux_sym_9532.lift (φ.comp j) fun α => aux_sym_5944 _ ((aux_sym_3081.1 u.1 u.2).2.2 α)
  have g2 : ∀ l S, map j (γ₁ (l, S)) = C (j D) * γ₀ l S := fun l S => map_injective φ φ.injective (by
    rw [map_map, g1, map_mul, map_C, aux_sym_6713]
    rfl)
  have cn : AuxNs3658 n a b e' (gen (aux_sym_10091 j G)) fun l S => map j (γ₁ (l, S)) := by
    refine ⟨fun l S => ?_, fun k _ χ x x0 hx => ?_⟩
    · show (map j (γ₁ (l, S))).IsHomogeneous _
      rw [g2]
      exact (can.1 l S).C_mul _
    obtain ⟨w, c, li, s, c0, hc⟩ := can.2 k χ x x0 hx
    refine ⟨w, χ (j D) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 d0) c0, fun l S => ?_⟩
    show eval₂ χ x (map j (γ₁ (l, S))) = _
    rw [g2, eval₂_mul, eval₂_C, hc]
    ring
  refine ⟨⟨e', _, ((o.sat N K _).2.2.2.2.2.1 n a b e' _).2 cn, fun l S α => (coeff_map j _ α).symm ▸ hO _, fun L' _ χ O' x cm hx aux_sym_8863 ⟨i, aux_sym_6817⟩ => ?_⟩, fun l _ ⟨i, li⟩ => ?_⟩
  · subst cm
    by_contra! h
    obtain ⟨m, -, q, hq, e⟩ := (aux_sym_3081.2 i).2.1
    have aux_sym_6612 : 0 < O'.valuation (χ (j D ^ 2)) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 (pow_ne_zero 2 d0)))
    have mem := aux_sym_3817 ii D (H := Sum.elim (aux_sym_10091 (φ.comp j) G) fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ u.1 u.2) (q := q) (H₁ := Sum.elim (fun t => C D * G t) γ₁) (f := X i ^ m)
      (fun t α => aux_sym_5944 _ ((hq t).2 α)) (Sum.forall.2 ⟨fun t => by
        rw [Sum.elim_inl, Sum.elim_inl, map_mul, map_C]
        rfl, g1⟩) (by
        rw [map_pow, map_X]
        exact e)
    have := small (f := χ.comp j) (O := O') hO aux_sym_8863 (G := Sum.elim (fun t => C D * G t) γ₁) aux_sym_6612 (Sum.forall.2 ⟨fun t => by
      rw [Sum.elim_inl, eval₂_mul, ((aux_sym_6198 L' χ x).1 hx).2 t, mul_zero, map_zero]
      exact aux_sym_6612, fun u => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact h u.1 u.2⟩) mem
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow O'.valuation (x i), aux_sym_6817, one_pow, mul_one, RingHom.comp_apply, map_pow j] at this
    exact lt_irrefl _ this
  · obtain ⟨P, P', pp, hP⟩ := pc
    obtain ⟨O', rfl⟩ := up φ O
    have aux_sym_1403 : ∀ t, aux_sym_87 Z k t → φ (j D) * t ∈ O' := fun t ⟨c, hc, e⟩ => aux_sym_176 O' (hO D) (fun m => by
      obtain ⟨x, h⟩ := aux_sym_5944 _ (hc m)
      rw [← show φ (j x) = φ (j D) * c m from h]
      exact hO x) e
    have aux_sym_7933 : l i ≠ 0 := fun z => by
      rw [z, map_zero] at li
      exact zero_ne_one li
    have u : O'.valuation (φ (l i)) = 1 := le_antisymm ((O'.valuation_le_one_iff _).2 (((O'.comap φ).valuation_le_one_iff _).1 li.le)) (by
      have : φ (l i)⁻¹ ∈ O' := ((O'.comap φ).valuation_le_one_iff _).1 (by rw [map_inv₀, li, inv_one])
      rwa [← O'.valuation_le_one_iff, map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero φ).2 aux_sym_7933)))] at this)
    obtain ⟨m, x0, le⟩ := row O' ((map_ne_zero φ).2 d0) pp (fun s t => aux_sym_1403 _ ((hP s).2 t).2) (l := fun s => φ (l s)) u
    refine ⟨L, inferInstance, φ, O', _, rfl, (aux_sym_6198 L φ _).2 ⟨x0, fun t => ?_⟩, fun s => aux_sym_1403 _ ((hP m).2 s).1, (congrArg O'.valuation (map_pow φ (j D) 2)).trans_le le⟩
    let _ := (φ.comp j).toAlgebra
    have z : aeval (P m) (G t) = 0 := (eval_map (φ.comp j) (P m) (G t)).symm.trans ((hP m).1 t)
    exact (aux_sym_226 (hG t) (φ (j D)) (P m)).trans (by rw [z, mul_zero])

theorem aux_lem_2768 : AuxStruct3 → AuxStruct338 → ringHomDef_79 → finrankRingHomAlgHomDef_2 → finrankCoeffDef := by
  intro o e fs ⟨c, cc, hc⟩
  refine ⟨fun σ => c σ + 2, ((e.fld_1204 c fun _ => 2).2 cc (Computable.const 2)).1, fun σ s N n d a b K _ _ F l a0 aux_sym_3431 H h1 hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, aux_sym_1531, aux_sym_4528, nN, hG, eg, -, aux_sym_5944, aux_sym_3081, pc⟩ := hc σ s N n d a b K F l a0 aux_sym_3431 φ H h1 hF
  refine ⟨D ^ 2, pow_pos aux_sym_1531 2, ?_, fun O => ?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg D) aux_sym_4528 2).trans (e.aux_sym_9467 (c σ) 0 _ 0 2 H H Module.finrank_pos h1).2.2.2.2.1
  have q := aux_sym_9532.aux_sym_216 o fs (algebraMap (𝓞 K) K) φ RingOfIntegers.coe_injective (D := D) (Nat.cast_ne_zero.2 aux_sym_1531.ne') nN hG
    (fun t m => (aux_sym_5944 t m).imp fun x h => h.trans (by rw [map_natCast])) aux_sym_3081 pc O fun x => int O x.isIntegral_coe
  rwa [eg, map_natCast, ← Nat.cast_pow] at q
end aux_sym_7646.E
