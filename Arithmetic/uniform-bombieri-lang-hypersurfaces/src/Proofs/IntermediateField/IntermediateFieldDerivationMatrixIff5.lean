import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem11

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3425
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Module aux_sym_9017.AuxNs6254
open AuxNs5946 (aux_sym_7787)
theorem iff_of_ring_hom_lem_26 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ aux_sym_81 φ G ↔ ∃ g ∈ G, (g, b) ∈ aux_sym_8744 φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, aux_lem_12392.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (aux_lem_12392.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem aux_sym_4392 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_7269 : auxDef_10264) (aux_sym_8860 : auxDef_14185) (aux_sym_8551 : auxDef_13503) (psi : auxDef_8735) (aux_sym_4311 : ringHomAlgHomOptionDef) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra aux_sym_7787 k] [Algebra aux_sym_7787 F] [IsScalarTower aux_sym_7787 k F] (aux_sym_3939 : AuxNs15 aux_sym_7787 k) (ge : AuxNs360 k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : AuxStruct153 z D) {n N : ℕ} (aux_sym_3409 : Box k F (aux_sym_4644 D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (aux_sym_7758 : IsTranscendenceBasis aux_sym_7787 s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra aux_sym_7787 S) (_ : IsScalarTower F K S) (_ : IsScalarTower aux_sym_7787 F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation aux_sym_7787 S S) (a : K), AuxStruct153 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ AuxNs2754 (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → AuxNs34 k K w) ∧
        (auxDef_13048 k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (aux_sym_4644 D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, aux_sym_444, j, a, fr, aux_sym_3795, hξ, aux_sym_7827, tt, aux_sym_6357, un, aux_sym_6786, lo, hc, hs, hx, hj, hF, aux_sym_5436, hV, a0, hγ⟩ :=
    aux_sym_4311 k F K aux_sym_3939 f.fg ge _ N aux_sym_3409 β κ s y aux_sym_7758 ty
  have := aux_sym_7755 k Ω
  have h_step_54189 : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := aux_sym_6664 aux_sym_6357.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨aux_sym_8582, fL, -⟩ := (aux_sym_7649 Ω L (AuxNs15.top Ω aux_sym_7827) _ _ h_step_54189).1
  obtain ⟨D', f', -⟩ := (aux_sym_7649 k K f.fg _ _ (alg_hom_lem_93 aux_sym_3795 ty)).1
  obtain ⟨c, c0, hc0⟩ := (aux_sym_8551 k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel aux_sym_8860 ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim aux_sym_444 (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨aux_sym_2800, h_step_48601⟩ := aux_sym_4856 aux_sym_1466 aux_sym_7827 aux_sym_6357 aux_sym_6786 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, h_step_21083, -⟩ := (aux_sym_7649 aux_sym_7787 S aux_sym_2800 _ _ h_step_48601).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, aux_sym_444, Δ, c ^ n * a, h_step_21083, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, aux_sym_1303, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ aux_sym_8582 (algebraMap F S ∘ s) _ Δ aux_sym_7827 tt fL aux_sym_6357 un aux_sym_6786 lo hc hs hY h_step_21083 F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at aux_sym_1303
  have h_step_14387 : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, AuxStruct77 aux_sym_8582 w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ aux_sym_8744 φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, iff_of_ring_hom_lem_26]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' aux_sym_4644 D' w), (g, b) ∈ aux_sym_8744 φ := fun w b => by
    simp only [h_step_14387, pow_zero, ← R, aux_iff_lem_1336]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ aux_sym_8744 φ := fun g => aux_lem_12392.2 (hj g)
  refine ⟨Ψ, aux_sym_1303, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := iff_of_ring_hom_lem_26.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, mem_of_submodule_lem_116 _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : aux_sym_4644 D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (aux_lem_27122 (this ▸ e))
    refine (aux_sym_8551 k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, of_alg_hom_card_lem_2 j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := aux_sym_444) (fun i => ?_) aux_sym_5436) (fun i => aux_sym_177 j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (iff_of_ring_hom_lem_26.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (aux_mem_lem_1606 e one_ne_zero)
  · obtain ⟨m, -, g, aux_sym_6713, hg⟩ := (aux_sym_7269 k K f.fg _ _ D' f' _ x).1 gt
    have hg' : AuxStruct77 aux_sym_8582 m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := aux_sym_308.2 fun o => by
      rw [R]
      refine subset_span ⟨_, aux_sym_308.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ aux_sym_6713), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (h_step_14387 _ _ _).1 p
    have r := aux_decl_178 hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ aux_sym_8744 φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine mem_of_submodule_lem_116 _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (aux_decl_209 aux_sym_5436 (hV _ (iff_of_ring_hom_lem_26.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem aux_lem_15151 : aux_sym_9017.auxDef_882 := by
  intro aux_sym_7649 aux_sym_1466 _ aux_sym_7269 _ aux_sym_8860 aux_sym_8551 psi aux_sym_1029 aux_sym_10110 aux_sym_2061 aux_sym_4311 k F K _ _ _ _ _ _ _ _ _ _ _ aux_sym_3939 fg ge σ _ _ z D lam W f aux_sym_5737 aux_sym_3409
  classical
  have := aux_sym_7755 k F
  have aux_sym_5389 : AuxNs15 k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := aux_sym_3409
    exact T.fg
  obtain ⟨β, _, s, aux_sym_7758⟩ := AuxNs6253.aux_exists_lem_105 (aux_sym_3939.trans aux_sym_5389)
  have := Fintype.ofFinite β
  refine ⟨fun aux_sym_6786 => ?_, fun gt m m0 d lv aux_sym_7125 => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := aux_sym_6786 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨aux_sym_2073, aux_sym_10730, -⟩ := (aux_sym_7649 F K (AuxNs15.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, h_step_21083, a0, H⟩ := aux_sym_4392 aux_sym_7649 aux_sym_1466 aux_sym_7269 aux_sym_8860 aux_sym_8551 psi aux_sym_4311 aux_sym_3939 ge f aux_sym_3409 aux_sym_7758 ty
    obtain ⟨Ψ, aux_sym_1303, aux_sym_10622, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := aux_sym_6786 u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have aux_sym_7167 : aux_sym_7980 aux_sym_2073 y = 1 := Matrix.det_isEmpty
    have st := aux_sym_1029 F K S β τ Empty s ξ y aux_sym_2073 Δ aux_sym_7758 aux_sym_10730 h_step_21083 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 aux_sym_1303 (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (aux_sym_6786 u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (aux_sym_7167.trans_ne one_ne_zero) aux_sym_5737 aux_sym_10622
      (fun v _ => by simpa using sc v _ _ aux_sym_1303.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [aux_sym_6360, aux_sym_7167, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, aux_sym_2073, aux_sym_10730, g, aux_sym_6713, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← aux_sym_10730.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at aux_sym_7125
      exact_mod_cast aux_sym_7125
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, h_step_21083, a0, H⟩ := aux_sym_4392 aux_sym_7649 aux_sym_1466 aux_sym_7269 aux_sym_8860 aux_sym_8551 psi aux_sym_4311 aux_sym_3939 ge f aux_sym_3409 aux_sym_7758 aux_sym_10730.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, aux_sym_1979⟩ := aux_sym_10110 F K aux_sym_10730.fg κ y aux_sym_2073 aux_sym_10730 m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => aux_sym_308.1 hg _
    obtain ⟨Ψ, aux_sym_1303, aux_sym_10622, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := aux_sym_2061 F K S β τ κ s ξ y aux_sym_2073 Δ aux_sym_7758 aux_sym_10730 h_step_21083 M x Ψ a m _ _ lam W aux_sym_1303 aux_sym_1979 aux_sym_5737 aux_sym_10622
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (aux_sym_8551 k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine aux_decl_297 aux_sym_10730.tb.1 aux_sym_6713 (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := aux_sym_251 F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end aux_sym_9017.AuxNs3425
