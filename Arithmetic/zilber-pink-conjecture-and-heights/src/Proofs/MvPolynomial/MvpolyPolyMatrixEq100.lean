import Proofs.Derivation.DerivationMvpolyPolyDefs4
import Proofs.MvPolynomial.MvpolyPolyIdeal51
import Proofs.Matrix.MatrixTraceLinearMapEq3
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyMatrixRingHom16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.aux_sym_8971
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.H.AuxNs991 aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P
open aux_sym_9078.aux_sym_3096 (aux_sym_1037)
open aux_sym_9078.aux_sym_3096.aux_sym_787 (aux_sym_5800)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : aux_sym_5046 n ℂ} {D : AuxStruct54}

theorem aux_decl_152 {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : aux_sym_6071 j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (aux_sym_1037 t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (aux_sym_1037 t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, aux_sym_1037 t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, aux_sym_9078.aux_sym_10572.eval_lem ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem aux_sym_2765 (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (aux_sym_6671.N.aux_lt_lem_969 ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem aux_sym_236 (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_eq_lem_14526 O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact aux_sym_6671.N.aux_lt_lem_969 ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem aux_eq_lem_12854 (cn : auxDef_10560) {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_68 (aux_sym_47 γ y) = aux_sym_364 D γ * D.aux_sym_68 y * aux_sym_364 D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = aux_sym_364 D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : aux_sym_364 D γ * D.aux_sym_905 y = D.aux_sym_905 (aux_sym_47 γ y) * aux_sym_364 D γ := by
    have := (aux_sym_2902.Ab.aux_lem_19037 ((cn D).2.2.1 γ h).1).2 (aux_sym_135 y)
    rw [← e, AuxStruct54.aux_sym_905, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : aux_sym_364 D γ * D.aux_sym_68 y = D.aux_sym_68 (aux_sym_47 γ y) * aux_sym_364 D γ := by
    simp only [AuxStruct54.aux_sym_68, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (aux_sym_364 D γ), a, mul_assoc]
  rw [b, mul_assoc, show aux_sym_364 D γ * aux_sym_364 D γ⁻¹ = 1 from (L.aux_eq_lem_10532 γ).1, mul_one]
theorem aux_sym_140 {γ : aux_sym_5527 D.n} {g : aux_sym_5046 D.n ℚ} {w s : aux_sym_5046 D.n ℤ} {P : aux_sym_5046 D.n ℂ} (u : IsUnit g.det) (e : g * aux_sym_5088 γ⁻¹ * aux_sym_5078 w = aux_sym_5078 s * (g * aux_sym_5088 γ⁻¹))
    (h : ∀ i j, O.valuation ((aux_decl_38 g * P : aux_sym_5046 D.n ℂ) i j) < 1 ∧ ((1 - P) * aux_decl_38 g⁻¹ : aux_sym_5046 D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - aux_sym_364 D γ * P * aux_sym_364 D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (aux_sym_364 D γ * P * aux_sym_364 D γ⁻¹) : aux_sym_5046 D.n ℂ) i j) < 1 := by
  have z : ∀ a : aux_sym_5046 D.n ℤ, (Rat.castHom ℂ).mapMatrix (aux_sym_5078 a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : aux_decl_38 g * aux_sym_364 D γ⁻¹ * w.map Int.cast = s.map Int.cast * (aux_decl_38 g * aux_sym_364 D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show aux_sym_5088 γ⁻¹ = aux_sym_5078 (γ⁻¹).1 from rfl, z] at this
  have g1 : aux_decl_38 g⁻¹ * aux_decl_38 g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : aux_sym_364 D γ * aux_sym_364 D γ⁻¹ = 1 := (L.aux_eq_lem_10532 γ).1
  have aux_sym_8244 : aux_sym_364 D γ⁻¹ * aux_sym_364 D γ = 1 := (L.aux_eq_lem_10532 γ).2
  have : (1 - aux_sym_364 D γ * P * aux_sym_364 D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (aux_sym_364 D γ * P * aux_sym_364 D γ⁻¹) =
      aux_sym_364 D γ * ((1 - P) * aux_decl_38 g⁻¹ * (s.map Int.cast * (aux_decl_38 g * P * aux_sym_364 D γ⁻¹))) := by
    have k : aux_sym_364 D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * aux_sym_364 D γ = aux_decl_38 g⁻¹ * s.map Int.cast * aux_decl_38 g := by
      rw [← one_mul (aux_sym_364 D γ⁻¹), ← g1, mul_assoc (aux_decl_38 g⁻¹), mul_assoc (aux_decl_38 g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, aux_sym_8244, mul_one, mul_assoc]
    calc _ = aux_sym_364 D γ * (1 - P) * (aux_sym_364 D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * aux_sym_364 D γ) * (P * aux_sym_364 D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (aux_sym_2765 (fun _ _ => intCast_mem O _) (aux_sym_2765 (fun i j => (h i j).2) (aux_sym_2765 (fun _ _ => intCast_mem O _)
    (aux_sym_2765 (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem aux_lem_5333 : auxDef_8482 := by
  intro lv aux_sym_1033 aux_sym_6753 cn m0 pc hk core aux_sym_1110 cos aux_sym_8784 aux_sym_5829 aux_sym_10449 aux_sym_2756 sep aux_sym_8430 S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := aux_sym_6753 D
  obtain ⟨k, w⟩ := (aux_sym_151 C).full
  obtain ⟨ζ, z, G⟩ := aux_sym_10449 D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (aux_sym_1033 D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.aux_lem_29828⟩⟩
  obtain ⟨al, aux_sym_1110⟩ := aux_sym_1110 D y cm
  obtain ⟨N₀, Δ, aux_sym_3759, core⟩ := core D y cm.1 al
  obtain ⟨c1, aux_sym_1110⟩ := aux_sym_1110 N₀ aux_sym_3759
  obtain ⟨c0, aux_sym_8430⟩ := aux_sym_8430 D C c k w ζ z y G cm
  have x1 := aux_lem_27992 c1 aux_sym_9078.aux_sym_3096.aux_sym_787.aux_sym_5800.aux_decl_6
  obtain ⟨c2, h2⟩ := (x1.add (aux_lem_27992 (D.n ^ 2) ((aux_sym_9078.aux_sym_3096.aux_sym_787.aux_sym_5800.const 3).mul (aux_lem_27992 3 x1)))).add (aux_lem_27992 c0 (x1.add (aux_sym_9078.aux_sym_3096.aux_sym_787.aux_sym_5800.const 2)))
  refine ⟨ζ, Fintype.card (aux_sym_6119 C c), G.1, c2, fun Z N aux_sym_8426 n0 h_step_54634 => ?_⟩
  obtain ⟨l, q, O, lp, aux_sym_5249, aux_sym_9989, lq, q0, h_step_43129, aux_sym_2124, aux_sym_8466, fl⟩ := aux_sym_1110 Z N aux_sym_8426 n0 h_step_54634
  obtain ⟨r, p, aux_sym_6612, p1, p2, aux_sym_838⟩ := aux_sym_8430 q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z aux_sym_8426
  dsimp only at h2
  have aux_sym_8407 : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have aux_sym_6691 : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have aux_sym_5404 := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have aux_sym_6746 : ∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (aux_sym_47 γ x) i = D.aux_sym_9256 (aux_sym_364 D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have aux_sym_5343 : ∀ α, D.AuxNs199 D α → ∀ γ ∈ D.aux_sym_5807 3, ∀ a, ∀ x ∈ D.X, r * (z * aux_sym_1749 C c k α a (aux_sym_47 γ x)) =
      (D.aux_sym_9256 (aux_sym_364 D γ) x ^ k) ^ j * (r * (z * aux_sym_1749 C c k (α * aux_sym_5088 γ) a x)) := fun α i γ g a x b => by
    have := (aux_sym_8275 cn (aut γ g) b).1
    rw [((aux_sym_2756 D C c k w α i a).2 γ g x b).2, aux_sym_10665.aux_sym_120, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (aux_sym_5046 D.n ℚ), ∀ α, α ∈ 𝒜 ↔ aux_sym_4596 D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (aux_sym_1037 (C.θ 3 x)) (r * (z * aux_sym_1749 C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_step_18072 : ∀ α ∈ 𝒜, ∀ γ ∈ D.aux_sym_5807 3, α * aux_sym_5088 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (aux_sym_9938 (aut γ g) b)
    rw [aux_sym_5343 α ((h𝒜 α).1 h).1.1.1 γ g a x b, aux_decl_152 p2 (aux_sym_6746 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (aux_sym_8275 cn (aut γ g) b).1))⟩
  refine ⟨l, lp, aux_sym_5249, by omega, aux_sym_9989, aux_sym_5829 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * aux_sym_1749 C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (aux_sym_10006 D).smul_mem ((aux_sym_10006 D).smul_mem
      (aux_sym_2756 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_step_18072 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, AuxNs6496.aux_lem_9130 p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((aux_sym_2756 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [aux_sym_5343 α ((h𝒜 α).1 h).1.1.1 γ g _ x b, aux_sym_6746 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (aux_eq_lem_15107 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, aux_sym_3262, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, aux_sym_4593, aux_sym_1850⟩, -, -, aux_sym_9054⟩ := m0 D (aux_sym_2902.auxDef_13783 C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨aux_sym_8784 D C σ _ _ u _ _ v α β q mk mk' aux_sym_3262 i d, fun a t b => ?_⟩, ⟨_, _, v, mk', aux_sym_3262⟩, fun i a => ?_⟩
    · have aux_sym_7414 := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (aux_sym_2902.auxDef_13783 C).tot (3 * M) _ _ _ u' aux_sym_7414 (dvd_mul_right _ _) aux_sym_4593 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((aux_sym_9054 _ _ _ aux_sym_7414 (dvd_mul_right _ _) ((aux_sym_1850 _ aux_sym_7414 _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (aux_sym_1037 (C.θ 3 t')) = aux_sym_1037 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (aeval_eq_of_ring_hom_lem_2 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, aux_decl_152 p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, aux_decl_152 p2 (t := C.θ 3 x) (t' := aux_sym_9078.F.aux_sym_138 (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [aux_sym_6612.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := aux_sym_236 lp aux_sym_2124
  have aux_sym_7392 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v aux_sym_8466 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) aux_sym_7392)) (fun a i j => (lt _).2 (aux_sym_7392.trans (b a i j)))
    (fun a h i => (lt _).2 (aux_sym_7392.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_step_18072 g ((h𝒜 g).2 ⟨g1, aux_sym_838 g g1 g2⟩) _ (inv_mem δ.2))
  have aux_sym_5578 : ∀ γ, (aux_sym_364 D γ).map σ = aux_sym_364 D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [aux_eq_lem_12854 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, aux_sym_5578, aux_sym_5578]
  exact aux_sym_140 ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs aux_sym_8244 i j

end aux_sym_6671.aux_sym_7103.aux_sym_8971
