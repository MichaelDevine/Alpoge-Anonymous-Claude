import Proofs.General.AuxModule55
import Proofs.Matrix.MatrixComplex10
import Proofs.NumberField.NumberFieldMatrixLinearMap2
import Proofs.Polynomial.PolyRingHomSubgroup
import Proofs.NumberField.NumberFieldMatrixLinearMap8
import Proofs.Scheme.SchemeLocalizationRingHomEq
import Proofs.Matrix.MatrixLinearMapRingHomEq
import Proofs.Matrix.MatrixLinearMapRingHomEq3
import Proofs.General.AuxDefs21

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}

def aux_decl_845 (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (aux_sym_9092 (Fin g))) :=
  Subalgebra.centralizer ℚ {y | matrixLinearMapComplexDef_14 Ω y}

theorem iff_of_matrix_complex_lem_8 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) {u} : u ∈ aux_decl_845 Ω ↔ aux_sym_9993 Ω u := by
  exact ⟨fun k => of_linear_map_lem_11 h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem aux_sym_3305.aux_sym_117 (h : aux_sym_3305 A X π) {G : AddSubgroup (AuxNs372.AuxStruct92 A)} [Finite G] : aux_sym_1383.AuxStruct24 (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := aux_eq_lem_6265 (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := AuxNs4764.aux_lem_29426 a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def AuxNs3718 (π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A) (σ : AuxNs181 K) (u u' : End ℚ (aux_sym_9092 (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : AuxNs181 K} {u u' u'' v v' : End ℚ (aux_sym_9092 (Fin g))} {N N' : ℕ}

theorem AuxNs3718.left (h : AuxNs3718 π σ u u' N) (n : ℕ) : AuxNs3718 π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem AuxNs3718.right (h : AuxNs3718 π σ u u' N) (n : ℕ) : AuxNs3718 π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem AuxNs3718.add (h : AuxNs3718 π σ u u' N) (k : AuxNs3718 π σ v v' N) : AuxNs3718 π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem AuxNs3718.mul (h : AuxNs3718 π σ u u' N) (k : AuxNs3718 π σ v v' N') : AuxNs3718 π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem aux_sym_3305.aux_eq_lem_6808 (h : aux_sym_3305 A X π) (σ : AuxNs181 K) (a : aux_sym_9092 (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.aux_sym_117 (G := ⊥)).full a
  refine (h.aux_sym_1139 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem aux_sym_3305.aux_lem_12310 (h : aux_sym_3305 A X π) (p : AuxNs3718 π σ u u' N) (q : AuxNs3718 π τ u' u'' N) : AuxNs3718 π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.aux_eq_lem_6808 σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem aux_sym_3305.aux_eq_lem_9450 (h : aux_sym_3305 A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : AuxNs3718 π σ u u' N) (q : AuxNs3718 π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ AuxStruct291 (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.aux_eq_lem_6808 σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := aux_eq_lem_6265 (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem aux_sym_3305.aux_ne_zero_lem_349 (h : aux_sym_3305 A X π) (u : End ℚ (aux_sym_9092 (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := aux_lem_29426 u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem aux_sym_3305.finset_eq_lem_39 (h : aux_sym_3305 A X π) (l : u ∈ aux_decl_845 X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ aux_decl_845 X.Ω, AuxNs3718 π σ u u' N) ∧ ∃ S : Finset aux_sym_4014, ∀ σ : AuxNs181 K, (∀ z ∈ S, σ.1 z = z) →
      AuxNs3718 π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.aux_sym_299 h (ψ := N • u) ((iff_of_matrix_complex_lem_8 X.aux_sym_5355.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (aux_sym_6446.finset_eq_lem_86 p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.aux_sym_378 h (aux_sym_6446.aux_lem_33048 p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (aux_decl_845 X.Ω).smul_mem ((iff_of_matrix_complex_lem_8 X.aux_sym_5355.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem aux_sym_3305.aux_sym_47 (h : aux_sym_3305 A X π) : ∃ α : AuxNs181 K →* (aux_decl_845 X.Ω ≃ₐ[ℚ] aux_decl_845 X.Ω), Finite α.range ∧
    ∀ σ (u : aux_decl_845 X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : aux_decl_845 X.Ω => h.aux_ne_zero_lem_349 u.1
  choose f m r using fun σ (u : aux_decl_845 X.Ω) => (h.finset_eq_lem_39 u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : aux_decl_845 X.Ω} {N'} (n' : N' ≠ 0) (p : AuxNs3718 π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : aux_decl_845 X.Ω) = u' :=
    Subtype.ext (h.aux_eq_lem_9450 (n u) n' (r σ u) p)
  let F (σ) : aux_decl_845 X.Ω →+* aux_decl_845 X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : AuxNs181 K →* aux_decl_845 X.Ω →ₐ[ℚ] aux_decl_845 X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (AuxNs181 K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.aux_lem_12310 ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (aux_decl_845 X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (aux_decl_845 X.Ω)
    choose S hS using fun i => (h.finset_eq_lem_39 (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : AuxNs181 K) (z : T) : aux_sym_4014 := σ.1 z
    have aux_sym_8806 : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => aux_sym_2554.W.aux_sym_7915.aux_lem_21316 (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, aux_sym_8806.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.finset_eq_lem_39 (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end aux_sym_4240.aux_sym_7528

end
