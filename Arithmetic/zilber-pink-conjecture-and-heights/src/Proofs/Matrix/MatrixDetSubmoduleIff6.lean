import Proofs.IntermediateField.IntermediateFieldPolyMatrix31
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.Matrix.MatrixDetSubmoduleMem4
import Proofs.General.AuxLemmas1461

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxNs6154
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 AuxNs924 aux_sym_4729.K
variable {R n l : ℕ} {ι : Type} {v : ι → aux_sym_3583 n ℂ}

theorem aux_sym_143 {x : aux_sym_3583 n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : aux_sym_3583 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem aux_lem_22712 {k : Type} [Field k] (f : k →+* ℂ) {S : Set (aux_sym_3583 n k)} {W : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : aux_sym_3583 n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem aux_lem_8945 {U : aux_sym_5898 n} (h : aux_sym_5021.aux_sym_5784 R U) : Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 U : Set (aux_sym_3583 n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ aux_sym_5021.aux_sym_8288 R x} => aux_sym_135 (aux_sym_8218 t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine aux_lem_22712 Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact aux_lem_22712 (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ aux_sym_5021.aux_sym_8288 R x} => aux_sym_135 (aux_sym_8218 t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem aux_lem_5139 {β : Type} [AuxNs165 ℂ β] {S : Unit × β → Prop} (b : aux_sym_6058 R) (c : aux_decl_368 ℂ β ≤ R) (h : aux_sym_7604 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ auxDef_6426 ℂ (A 3 R) y :=
  have z : ∀ R, aux_decl_368 ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (AuxNs366.aux_lem_6471 Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => aux_sym_8505 (AuxNs366.aux_sym_8548.1 Unit β _ (AuxNs4961.aux_sym_7269 b) (z _) (AuxNs4961.aux_sym_151 c) () y (fun j => j.elim) q j) AuxNs4961.aux_eq_lem_6854.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem det_complex_ne_zero_lem (b : aux_sym_6058 R) (H : aux_sym_7836.AuxNs4060 n l) (L : MatrixSumStruct n) (h1 : aux_sym_270 H.L R) (h2 : aux_sym_270 L R) (aux_sym_6589 : ∀ t, aux_sym_5021.aux_sym_8288 R (v t)) :
    aux_decl_368 ℂ (aux_sym_5046 n ℂ) ≤ A 30 R ∧ aux_sym_7604 (A 30 R) fun p : Unit × aux_sym_5046 n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : aux_sym_3583 n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : aux_sym_3583 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := AuxNs366.aux_lem_10622.aux_sym_10768 b
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : MatrixSumStruct n}, aux_sym_270 L R → ∀ k, aux_sym_8737 ℂ (aux_sym_10768 b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => aux_lem_17504 (h.2 k y.1 y.2.1) (P.aux_sym_105 b)⟩
  have := z h1
  have := z h2
  have : ∀ t, aux_sym_8737 ℂ (aux_sym_10768 b) (v t) 0 := fun t => ⟨fun y => aux_sym_6589 t y.1⟩
  clear z
  unfold ad
  exact ⟨aux_sym_5 (aux_sym_10768 b) _ 30, aux_sym_10488 (aux_sym_10768 b) 30⟩
theorem aux_lem_3761 (aux_sym_8571 : aux_sym_4504.auxDef_13442) : submoduleComplexDef_19 (A 34) := fun D 𝔱 R aux_sym_10991 b => by
  obtain ⟨-, l, H, P, m1, aux_sym_1112, -, aux_sym_9946, aux_sym_3185⟩ := aux_sym_8571 D 𝔱 aux_sym_10991 b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := aux_sym_5566.aux_sym_1457 m1 b.1.2.1.1 (aux_sym_5566.aux_le_lem_8616 B)
  have s' : aux_sym_270 H'.L (A 1 R) := aux_lem_30828 s (aux_sym_5566.aux_le_lem_7395 B (by have := aux_sym_5566.aux_le_lem_8616 B; omega))
  rw [aux_lem_8945 b.2.2.1] at aux_sym_3185 ⊢
  obtain ⟨c, d⟩ := det_complex_ne_zero_lem (v := fun t : {x // x ∈ 𝔱 ∧ aux_sym_5021.aux_sym_8288 R x} => aux_sym_135 (aux_sym_8218 t.1)) (AuxNs4961.aux_sym_7269 B) H' D.L s' (aux_lem_30828 b.1.2.1 (AuxNs4961.aux_sym_151 le_rfl))
    fun t i => aux_sym_8505 ((congrArg (aux_sym_1701 R) (Complex.ofReal_ratCast _)).mpr (aux_lem_19932 (t.2.2 i))) (AuxNs4961.aux_sym_151 le_rfl)
  obtain ⟨P', ⟨p1, p2, aux_sym_838⟩, a⟩ := aux_lem_5139 (AuxNs4961.aux_sym_7269 (AuxNs4961.aux_sym_7269 B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (aux_sym_1112.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, aux_sym_9946, mulVec_mulVec, mul_assoc], fun x hx => aux_sym_143.1 (mulVec_mulVec x P β ▸
      aux_sym_3185 _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', aux_lem_30828 s' (AuxNs4961.aux_le_lem_8047 (by omega)), fun i j => aux_sym_8505 (a (i, j, ())) (by rw [AuxNs4961.aux_eq_lem_6854, AuxNs4961.aux_eq_lem_6854]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => aux_sym_143.2 (aux_sym_838 x hx)⟩
theorem aux_decl_410 {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_7314 : aux_sym_4504.auxDef_6781) (aux_sym_8571 : aux_sym_4504.auxDef_13442) (g : AuxStruct114 F) (nm : AuxNs3439 F S) (sl : aux_sym_5021.auxDef_3777 F)
    (mod : M.auxDef_229 F S fun R 𝒢 => ∀ a ∈ 𝒢, aux_sym_4729.C.AuxNs2430 R a) (all : M.auxDef_8567 F S) : primeComplexDef (aux_sym_8270 F) S :=
  aux_lem_8255 g AuxNs366.aux_sym_1298 AuxNs366.aux_sym_4696 aux_sym_7314 (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.aux_sym_105 s.1⟩).r) sl (aux_lem_3761 aux_sym_8571) (aux_sym_4136 g (by omega)) mod all

end aux_sym_4729.AuxNs5718.AuxNs6154
