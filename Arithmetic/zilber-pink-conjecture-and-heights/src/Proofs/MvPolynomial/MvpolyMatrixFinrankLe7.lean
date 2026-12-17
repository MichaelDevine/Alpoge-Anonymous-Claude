import Proofs.Matrix.MatrixDetSubgroupDefs
import Proofs.Matrix.MatrixSubmoduleLinearMap89
import Proofs.MvPolynomial.MvpolyMatrixFinrank29
import Proofs.Scheme.SchemeNumberFieldMvpoly3

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace aux_sym_2832.B.aux_sym_190
theorem finset_card_le_lem_61 (X : aux_sym_190) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (aux_sym_5458 (g + r)),
    G.card ≤ (Fintype.card (aux_sym_6119 g M)).factorial * (4 * M) ^ Fintype.card (aux_sym_3063 g r M) ∧
      ∀ γ, AuxNs3229 γ → ∃ γ' ∈ G, AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_5353 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : aux_sym_5458 (g + r) // AuxNs3229 γ} := ⟨⟨1, X.aux_sym_9937⟩⟩
  choose π n H using fun γ : {γ : aux_sym_5458 (g + r) // AuxNs3229 γ} => X.complex_ne_zero_lem_47 (M := M) hM h2 γ.2
  let d : {γ : aux_sym_5458 (g + r) // AuxNs3229 γ} → (aux_sym_6119 g M ≃ aux_sym_6119 g M) × (aux_sym_3063 g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := aux_sym_3063 g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.aux_lem_7420 γ'.2
  refine ⟨γ'.2, (X.aux_iff_lem_897 _).2 ⟨X.aux_sym_7901 hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, aux_sym_4847⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.aux_lem_21341 hM h2 hi (X.aux_sym_9938 γ'.2 hT) (X.aux_sym_9938 h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← aux_lem_5761 q, ← aux_lem_32162]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, aux_sym_4847 (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.aux_sym_10662 hi γ'.2 hT, inv_mul_cancel, X.aux_sym_324, ← X.aux_sym_10662 hi h hT] at this

open MvPolynomial in
theorem mvpoly_complex_iff_lem_5 (X : aux_sym_190) (hM : 0 < M) (h2 : 2 ∣ M) {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {n : ℕ} {P : MvPolynomial (aux_sym_3063 g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (aux_sym_3063 g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ aux_sym_10858 g r, eval (co M T) P' = 0 ↔ eval (co M (aux_sym_47 γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.complex_ne_zero_lem_47 hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [eval_eq_lem_132]
  refine (aux_lem_28813 (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end aux_sym_2832.B.aux_sym_190

namespace aux_sym_2832.aux_sym_6390
theorem aux_lem_24070 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_1009 : N.aux_sym_7693) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    ∃ δ : aux_sym_5458 (g + r), AuxNs3229 δ ∧ AuxNs893.auxDef_5027 (aux_sym_47 δ.1 T) := by
  obtain ⟨γ, hc⟩ := (aux_sym_1009 g).1 (aux_sym_358 T) hT.2
  obtain ⟨a1, a2, -, aux_sym_3836, cs, -⟩ := aux_sym_9946 g r
  obtain ⟨b, hb⟩ : ∃ b : aux_sym_8656 g r ℤ, ∀ i j, |(toR (aux_sym_345 γ.1) * aux_sym_4028 T + aux_sym_4062 (aux_sym_10749 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (aux_sym_345 γ.1) * aux_sym_4028 T) i j), fun i j => by
      simpa [aux_sym_4062, sub_eq_add_neg] using abs_sub_round ((toR (aux_sym_345 γ.1) * aux_sym_4028 T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (aux_sym_1112 g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((aux_lem_19593 (aux_sym_4062 (aux_sym_10749 ℚ b)) (toR (aux_sym_345 γ.1) * aux_sym_4028 T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((aux_sym_1247 g).2.1 γ).1
  have aux_sym_4960 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 ((aux_sym_1112 g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (aux_eq_lem_305 ..).symm.trans
      ((congrFun (congrFun (congrArg (aux_sym_9334 ℚ) e') i) j).trans (aux_eq_lem_305 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (aux_eq_lem_305 ..).symm.trans
      ((congrFun (congrFun (congrArg (aux_sym_8803 ℚ) e') i) j).trans (aux_eq_lem_305 ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (aux_sym_358 T) hT.2 (aux_sym_4028 T) (aux_sym_9323 T) (a1 T hT).2.1).2.2.2.2 _ hγ (aux_sym_10749 ℚ b) s aux_sym_4960
  rw [show aux_sym_283 _ _ _ = T from (a1 T hT).1, ← e, ← (aux_sym_1247 _).1, ← (aux_sym_1247 _).1] at h4
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, -⟩ := a2 _ hc.1 (toR (aux_sym_345 γ.1) * aux_sym_4028 T + aux_sym_4062 (aux_sym_10749 ℚ b)) _ ((a1 T hT).2.1.add (((aux_sym_4960.map Rat.cast).add
    ((aux_lem_19593 (aux_sym_4062 (aux_sym_10749 ℚ b)) (toR (aux_sym_345 γ.1) * aux_sym_4028 T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨aux_sym_5336, aux_sym_5555.symm ▸ hc, aux_sym_3657.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun aux_sym_9236 i) j)).trans
    ((add_assoc (aux_sym_9323 T i j).re (aux_sym_4062 s i j) _).symm.trans (add_right_comm _ _ _))
end aux_sym_2832.aux_sym_6390

namespace aux_sym_2832.C
theorem aux_ne_zero_lem_415 {𝔲 : Sub r} (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) (c : aux_sym_6554 r → aux_sym_6119 g M) : ∃ Z : aux_sym_4509 g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ aux_sym_10858 g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.AuxStruct4 := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : aux_sym_6554 r => (LinearMap.proj o ∘ₗ linearMapDef_124 r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → aux_sym_6554 r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => aux_lem_8427 (aux_sym_4960 _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (aux_iff_lem_1686.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [aux_eq_lem_10197, aux_eq_lem_10197, aux_eq_lem_7716, aux_eq_lem_7716, show aux_sym_8218 S none = 0 by simp [aux_sym_8218, aux_sym_317, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (finsupp_eq_lem_18 _ _ _).trans_ne (pow_ne_zero _ (h _))
end aux_sym_2832.C
