import Proofs.General.AuxDefs4
import Proofs.NumberField.NumberFieldMvpolyFinrankEq6
import Proofs.MvPolynomial.MvpolyPolySubmodule24
import Proofs.Valuation.ValuationMvpolySubmoduleLe2
set_option autoImplicit false

open MvPolynomial aux_sym_4033
namespace aux_sym_7646
open AuxNs6904 AuxNs3298

theorem AuxNs3298.aux_sym_216 (o : AuxStruct3) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → aux_sym_123 N A) (fa : auxDef_2101 n d a b (aux_sym_10091 (algebraMap A K) G)) (sp : AuxNs4866 (gen (aux_sym_10091 (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        aux_sym_7087 n a b O (φ w * z) (aux_decl_279 (gen (aux_sym_10091 φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have aux_sym_1749 : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), aux_sym_10091 g (aux_sym_10091 f G) = aux_sym_10091 (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      aux_sym_7508 (gen (aux_sym_10091 φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (aux_sym_10091 φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.fld_2355 N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_decl_367 A T f
  have aux_sym_7117 : e.comp j = algebraMap A K := RingHom.ext aux_sym_7858
  obtain ⟨-, -, aux_sym_2758, γ, can⟩ := t A' e (aux_sym_10091 j G) e1 e2 (by rw [aux_sym_1749, aux_sym_7117])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 aux_sym_7858 fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have aux_sym_9285 : Function.Injective j := fun x y h => inj (by rw [← aux_sym_7858, ← aux_sym_7858, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (aux_sym_2758 + a * (n + 1) + b) := fun q => IsHomogeneous.of_map aux_sym_9285 (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → AuxNs3658 n a b aux_sym_2758 (gen (aux_sym_10091 φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu aux_sym_6589
    obtain ⟨ψ, hψ⟩ := aux_sym_755 L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (aux_sym_10091 j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b aux_sym_2758 γ can
    rw [← ((o.gen N A' J (aux_sym_10091 j G)).2.2.2 L ψ).1, aux_sym_1749] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 aux_sym_6589) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.aux_sym_8135 N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => aux_sym_2758 + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have aux_sym_10396 := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have aux_sym_1123 := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := aux_sym_1123.2 k ψ x aux_sym_10396.1 aux_sym_10396.2
      obtain ⟨l, S, h⟩ := ((o.fld_2043 N n a b aux_sym_2758 K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 aux_sym_10396).2 n w ⟨li, s⟩).1 aux_sym_1123.1).1 aux_sym_1123 k ψ x aux_sym_10396).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have aux_sym_4725 : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := aux_sym_8060 (Ω := AlgebraicClosure K) (fun k _ _ φ => MvpolyPolyNs18.ext (fun x y h => aux_sym_4725 (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have h_step_51736 := h0
  simp only [map_mul, mul_ne_zero_iff] at h_step_51736
  have aux_sym_6198 := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (aux_sym_10091 φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨aux_sym_2758, _, ((o.sat N L _).2.2.2.2.2.1 n a b aux_sym_2758 _).2 (cn L φ h_step_51736.1.1.1 h_step_51736.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx aux_sym_8863 ⟨i, aux_sym_6817⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      aux_lem_474 O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have aux_sym_6612 : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 h_step_51736.1.2))
    have := small (f := χ.comp φ) (O := O') hφ aux_sym_8863 (G := Sum.elim G γ₀) aux_sym_6612 (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((aux_sym_6198 L' χ x).1 hx).2 j, map_zero]
      exact aux_sym_6612, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, aux_sym_6817, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, aux_sym_8863, le⟩ := ht L φ O l h_step_51736.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (aux_sym_6198 L' χ x).2 ⟨x0, hx⟩, aux_sym_8863, (aux_lem_474 O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem aux_lem_30780 : AuxStruct3 → numberFieldFinrankCoeffDef_2 := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.aux_sym_2625 (finsetSumDef_19 s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → AuxNs2921 n d a b (sumDef_192 y) → (∀ α, AuxNs211 H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, aux_sym_7087 n a b O (D : L) (aux_sym_407 d (sumDef_192 y)))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, aux_sym_6786, p1, p2⟩ := aux_sym_363 x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : finsetSumDef_19 s N d → L), (∀ P : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (finsetSumDef_19 s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : AuxNs2921 n d a b (sumDef_192 x)
      swap
      · obtain ⟨u, u0, hu⟩ := o.fld_1633 s N n d a b A₀ K (sumDef_192 fun i : finsetSumDef_19 s N d => π (X i)) ((o.aux_sym_6299 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := aux_sym_6786 u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← aux_sym_2417 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← aux_sym_2417 _ _ x x0]
        exact hu L φ h2 h3
      have aux_sym_7974 := g.nice
      rw [← aux_sym_5862 o.aux_sym_6351 (algebraMap A₀ K) (fun i => π (X i)) x x0] at aux_sym_7974
      obtain ⟨w, aux_sym_6643, hw⟩ := aux_sym_216 o _ aux_sym_7974.1 aux_sym_7974.2.1
      obtain ⟨P, rfl⟩ := aux_sym_6786 w
      obtain ⟨c, hc⟩ := aux_sym_2926 P
      obtain ⟨c', hc'⟩ := aux_sym_373 c r
      refine ⟨_, c', ne P aux_sym_6643, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, aux_sym_10729, aux_sym_7296, aux_sym_1455⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [aux_sym_121]; exact (hc _ H hH fun i => (h4 i).2 ι).trans aux_sym_7296
      obtain ⟨D, aux_sym_1531, ⟨z, aux_sym_7014, aux_sym_619⟩, D1⟩ := aux_sym_4033.aux_sym_6445.aux_sym_2804 hr (int (fun i => (h4 i).1) P) h2 aux_sym_10729 hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, aux_sym_1531, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans aux_sym_10729) r))).trans aux_sym_1455, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.aux_sym_10284.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (aux_sym_6786.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z aux_sym_7014)
      rw [aux_sym_5862 o.aux_sym_6351 φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← aux_sym_619] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.aux_sym_6299 s N L F).2.2.2.1 d h3.aux_sym_3079).2.2.2
  have := hc L (fun α : finsetSumDef_19 s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end aux_sym_7646
