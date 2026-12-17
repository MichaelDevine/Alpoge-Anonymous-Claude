import Proofs.MvPolynomial.MvpolyPolyRingHomLe13
import Proofs.MvPolynomial.MvpolyPolyIdeal51
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.H.AuxNs991
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H.AuxNs6496 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800
open aux_sym_9078.F (aux_sym_138)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
open aux_sym_4729.AuxNs2420 (aux_sym_360)
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem ring_hom_complex_ne_zero_of_mvpoly_lem_2 (hm : mvpolyOptionAevalDef_5) (aux_sym_9136 : aux_sym_4729.AuxNs2420.auxDef_6409) (hz : aux_sym_2361 C ζ) (m : ℕ) (G : aux_sym_1905 (Option (Option (Fin (C.r 3))))) {Z : ℕ} (aux_sym_8675 : aux_sym_3620.aux_sym_6058 Z)
    (l1 : G.n ≤ Z) (aux_sym_1247 : G.M ≤ Z) (aux_sym_2187 : m ≤ Z) (aux_sym_3490 : C.r 3 ≤ Z) (int : ∀ i, aux_sym_4729.AuxNs2420.aux_sym_10453 G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = aux_sym_9717 C ζ c₀ x o) : ∀ Y (Λ : Σ l, aux_sym_899 C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ aux_sym_3620.E 1 (aux_sym_3620.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : aux_sym_4464 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = aux_sym_9717 C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← aeval_eq_of_ring_hom_lem_2, e, map_zero]
  obtain ⟨q, hq, eq⟩ := aux_sym_4729.AuxNs2420.eval_eq_zero_of_card_lem aux_sym_8675 ((Fintype.card_fin _).trans_le aux_sym_3490) fun c => int (some (some c))
  replace aux_sym_9136 := aux_sym_9136 G.n Z aux_sym_8675 l1
  have aux_sym_8407 : aux_sym_3620.E 1 Z ≤ aux_sym_3620.E 2 Z := aux_sym_3620.up le_rfl
  have aux_sym_6691 : G.n ^ G.n + (m + 2) ≤ aux_sym_3620.E 1 Z := aux_sym_4729.AuxNs2420.aux_decl_150 aux_sym_8675
  have aux_sym_5404 := aux_sym_3620.aux_le_lem_6896 1 Z
  replace aux_sym_8675 := aux_sym_8675.E 2
  generalize aux_sym_3620.E 2 Z = c2 at aux_sym_9136 aux_sym_8407 aux_sym_8675 ⊢
  generalize aux_sym_3620.E 1 Z = c1 at hq aux_sym_8407 aux_sym_6691 aux_sym_5404
  have y := ((aux_sym_360.aux_decl_6 (X := c2)).add (aux_sym_360.const c1)).add (aux_sym_360.const G.M)
  have he := ((aux_sym_360.const (X := c2) G.M).add ((aux_sym_360.aux_decl_6.mul aux_sym_360.aux_decl_6).mul ((((aux_sym_360.const (X := c2) (m + 2)).add (y.aux_sym_638.aux_sym_638.add (aux_sym_360.const 1))).add
    ((((((aux_sym_360.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex aux_sym_8675
  clear aux_sym_8407 aux_sym_6691 aux_sym_5404 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := eval_eq_zero_of_ring_hom_complex_lem Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := alg_hom_finset_eq_zero_lem G.bas (Y := Y + c1 + G.M) (aux_lem_9130 hq' (by omega)) (aux_lem_9130 hq (by omega)) G.pos
    (aux_lem_19769 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(aux_sym_4240.aux_sym_353 i).mono (by omega) (aux_le_lem_8195 _), aux_sym_2301 _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ aux_sym_638 Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have aux_sym_10744 : ∀ a, V a ∈ aux_sym_4464 G.x := fun a => aux_mem_lem_304 (pow_pos G.pos (aux_sym_638 Y')) (aux_mem_lem_2043 (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : aux_sym_4464 G.x →+* ℂ) a b, val φ (G.M ^ aux_sym_638 Y' * (V a - V b)) = G.M ^ aux_sym_638 Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [aux_lem_585 φ (pow_mem (natCast_mem _ _) _) (sub_mem (aux_sym_10744 a) (aux_sym_10744 b)), aux_lem_531 φ (natCast_mem _ _), aux_eq_lem_4,
      aux_lem_432 φ (aux_sym_10744 a) (aux_sym_10744 b)]
  have sp := fun x a b => spec (x := x) (A := aux_sym_4464 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (aux_sym_638 (aux_sym_638 Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (aux_decl_700 G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ aux_sym_638 Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : aux_decl_700 G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (aux_sym_9136 G.K G.x (Fin m) (fun a => G.M ^ aux_sym_638 Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => aux_lem_22566 ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((intermediate_field_finrank_le_of_alg_hom_lem G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have aux_sym_1168 : ∀ (φ : aux_sym_4464 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← aux_sym_10227 φ G.aux_sym_6480, e, aux_sym_290]
    obtain ⟨s, hs⟩ := ring_hom_complex_eq_of_poly_lem_4 hz.1 (b := val φ (G.ξ (some none))) (by
      have := aux_sym_1168 φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [aeval_eq_of_ring_hom_lem_2, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((eq_of_ring_hom_lem_129 φ s.toRingHom _).trans hs) (aux_sym_1168 _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.aux_sym_6480 _) aux_sym_10744 c
    by_contra! z
    refine ne (g.1.injective (aux_decl_955 Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [eq_of_ring_hom_lem_129, eq_of_ring_hom_lem_129, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 aux_sym_6544 using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), aux_lem_19769 (aux_le_lem_10267 Nat.lt_two_pow_self.le (card_prod_le_lem_8 n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.aux_sym_6480 _) aux_sym_10744 c
  have aux_sym_3999 := aux_lem_24080 (dvd_mul_right _ _) u
  have h_step_53953 : ∀ y : aux_decl_700 G.x, val φ y ∈ O := fun y => aux_iff_lem_131.1 (mem_of_ring_hom_lem_23 φ (aux_sym_1568 _) (aux_mem_lem_2043 y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.aux_sym_5331 i
    refine aux_lem_21016 aux_sym_3999 ?_
    rw [← aux_eq_lem_4 φ, ← aux_lem_585 φ (natCast_mem _ _) (aux_sym_1568 _ i), ← hf]
    exact (aux_sym_10227 φ G.aux_sym_6480 f).symm ▸ aux_sym_8037 O d f
  let ψ : aux_decl_700 G.x →+* O := (φ.comp (Subring.inclusion fun _ => aux_mem_lem_2043)).codRestrict O fun y => aux_lem_9595 φ (aux_mem_lem_2043 y.2) ▸ h_step_53953 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [aux_lem_9595 φ (aux_mem_lem_2043 y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (aux_sym_6544 (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, aux_sym_3999, one_pow, one_mul, hg, hg]
    simpa [aux_sym_899.aux_sym_8248] using h i))
  rw [SubringClass.coe_natCast, aux_eq_lem_4] at this
  exact this.ne (aux_lem_24080 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem aux_lem_16592 : aux_sym_4729.AuxNs2420.auxDef_2678 := by
  intro aux_sym_10896 _ aux_sym_10411 aux_sym_9136 eqn hm D C ζ hz m R aux_sym_7755 aux_sym_6506 l Y Λ hY x a c₀ b
  classical
  have aux_sym_8675 : aux_sym_3620.aux_sym_6058 R := aux_sym_7755.1
  have aux_sym_1028 := aux_sym_7755.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ aux_sym_3620.E 1 (aux_sym_3620.E 2 (aux_sym_3620.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, aux_sym_138 (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, aux_sym_138 (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, aux_sym_7014, aux_sym_619, -, g⟩ := aux_sym_10411 _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ x c)⁻¹ (aux_sym_9717 C ζ c₀ x)) 0 R aux_sym_8675
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact aux_sym_1028)
    obtain ⟨p, p1, p2, hp⟩ := aux_sym_4729.AuxNs2420.aux_lem_20585 aux_sym_7755 aux_sym_7014 g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((aux_sym_4958.X none).mul (aux_sym_9078.aux_sym_6091.I.prod_mem_lem_28 T fun c => some (some c))).aux_sym_60 (aux_sym_4958.aux_sym_62.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, aux_sym_6544⟩ := ring_hom_complex_ne_zero_of_mvpoly_lem_2 (c₀ := c₀) hm aux_sym_9136 hz m G (aux_sym_8675.mono aux_sym_7014) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [aeval_eq_of_ring_hom_lem_2, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = aux_sym_9717 C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, aux_lem_19769 n1 (Nat.pow_le_pow_right (by omega) (aux_sym_3620.aux_le_lem_7464 1 (aux_sym_3620.aux_le_lem_7464 2 aux_sym_619))), fun O u d t2 =>
      aux_sym_6544 x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (aux_sym_10118 (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 aux_sym_6544 using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, aux_lem_19769 (card_prod_le_lem_8 n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    aux_sym_6544 ⟨T, t1⟩ O (aux_lem_24080 (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [aux_sym_3620.aux_eq_lem_9873, aux_sym_3620.aux_eq_lem_9873]
  have := aux_sym_3620.aux_le_lem_6896 (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (aux_sym_4729.AuxNs2420.aux_decl_150 (aux_sym_8675.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((aux_sym_3620.aux_eq_lem_9873 ..).le.trans (aux_sym_10896 _ R aux_sym_8675 (aux_sym_4729.AuxNs2420.aux_decl_150 aux_sym_8675)))
end aux_sym_6671.H.AuxNs991
