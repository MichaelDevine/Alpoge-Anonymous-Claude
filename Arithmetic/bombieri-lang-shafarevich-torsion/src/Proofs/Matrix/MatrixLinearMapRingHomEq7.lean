import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.General.AuxEqLemmas9
import Proofs.Matrix.MatrixSubmoduleLinearMap23
import Proofs.Matrix.MatrixRingHomComplexNeZero
import Proofs.NumberField.NumberFieldMatrixLinearMap6
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs6173
open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528

theorem aux_sym_35 {K M : AuxStruct297} {A : AuxNs4256 K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} (h : aux_sym_3305 A X π)
    (σ : AuxNs181 K) (f : ∀ P : AuxNs372.AuxStruct92 A, 4 • P = 0 → σ • P = P) (u : aux_sym_4240.aux_sym_7528.aux_decl_845 X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : aux_sym_9092 (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.aux_sym_47
  let O : AddSubgroup (aux_sym_4240.aux_sym_7528.aux_decl_845 X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine aux_lem_14144 (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : aux_sym_9092 (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := aux_sym_1701.AuxNs4764.aux_iff_lem_550.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => aux_lem_4469 fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => aux_lem_4469 fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := aux_ne_zero_lem_716 h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have aux_sym_755 : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, aux_sym_755, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, aux_sym_755, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem aux_sym_5201 (aux_sym_8060 : auxDef_2992) (aux_sym_685 : auxDef_4336) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : aux_sym_9092 (Fin h) → Q} (aux_sym_5355 : aux_sym_6412 e W c ε θ)
    {a b : aux_sym_9092 (Fin h)} (l : a - b ∈ AuxStruct291 _) : aux_sym_5591 (aux_sym_10744 4 ε θ a) (aux_sym_10744 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := aux_sym_8060 h e W c ε θ aux_sym_5355
  obtain ⟨-, q, -⟩ := aux_sym_685 h e W c ε θ aux_sym_5355 T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (aux_iff_lem_2033.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end aux_sym_3085.P.AuxNs6173

open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_3085.P.AuxNs6173 in
theorem aux_sym_3085.P.aux_sym_6944 (aux_sym_8060 : aux_sym_3085.auxDef_2992) (aux_sym_685 : aux_sym_3085.auxDef_4336) (aux_sym_3592 : aux_sym_3085.algHomDef_233) : aux_sym_3085.auxDef_12274 := by
  intro K _ A m c s ψ hψ γ a a' r
  have aux_sym_7933 : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ aux_sym_7933]⟩
  obtain ⟨b', r'⟩ := s.un.aux_sym_8675.aux_eq_lem_6808 (aux_sym_3085.aux_sym_7594 s.le γ) b
  have aux_sym_5336 : ψ (a' - s.l • b') ∈ AuxStruct291 _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, aux_sym_3759, z⟩ := aux_ne_zero_lem_716 s.un.aux_sym_8675 (s.l • b)
  have aux_sym_5555 : N • ψ (s.l • b) ∈ AuxStruct291 _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := s.law γ N aux_sym_3759
  rw [(aux_sym_3592 _ _ _ _ _ _ s.aux_sym_5355 s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ aux_sym_3759 u1 aux_sym_8753 aux_sym_5555]
  refine aux_sym_5201 aux_sym_8060 aux_sym_685 s.aux_sym_5355 ?_
  have aux_sym_3657 : ψ (s.l • b') - U (ψ (s.l • b)) ∈ AuxStruct291 _ := s.un.low _ fun i => by
    have q := aux_sym_35 s.un.aux_sym_8675 (aux_sym_3085.aux_sym_7594 s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((iff_of_matrix_complex_lem_8 s.X.aux_sym_5355.sg).2 (of_matrix_linear_map_lem_5 hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← aux_sym_10939 _ aux_sym_5555 i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem aux_sym_5336 aux_sym_3657
  rwa [map_sub, sub_add_sub_cancel] at this
