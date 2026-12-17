import Proofs.Complex.ComplexMod17
import Proofs.NumberField.NumberFieldMvpolyPolyLt4
import Proofs.MvPolynomial.MvpolyPolyRingHomLe14

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.R
open Matrix Complex MvPolynomial aux_sym_6671 aux_sym_6671.H aux_sym_6671.AuxStruct54 NumberField
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_907 aux_sym_81)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 MvpolySubgroupComplexStruct6 aux_sym_5458)
open aux_sym_2832.aux_sym_7288 (aux_sym_638 ht aux_sym_7418 complexDef_221)
open Classical in
def algHomDef_249 : Prop := auxDef_8836 fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (aux_sym_138 (C.θ 3) c₀ p)) →
  aux_sym_4729.aux_sym_6058 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → aux_sym_4729.AuxNs2420.AuxNs4690 C ζ m₀ X → (∀ ψ ∈ Ψ, aux_sym_4729.AuxNs2420.aux_sym_10453 t (N * ψ) X) →
  ∀ a m (I : AuxStruct7 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AuxStruct297) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : aux_sym_360),
    AuxNs1472 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → aux_sym_6738 I ζ x (fun i => y i) → aux_sym_3620.E 9 X ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    algHomPrimeComplexDef I ζ m₀ (aux_sym_3620.E 9 X) P x y 𝒬
end AuxNs1671.R
namespace aux_sym_6671.H.AuxNs5354.AuxNs5273
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H.AuxNs6496 aux_sym_6671.H.AuxNs991 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800
open aux_sym_9078.F (aux_sym_138)
open aux_sym_3620 (E)
open aux_sym_4729.AuxNs2420 (aux_sym_10453)

open Classical in
theorem aux_lem_5210 (aux_sym_6922 : auxDef_5028) (hm : mvpolyOptionAevalDef_5) (aux_sym_939 : auxDef_3080) (pu : mvpolyPolyAlgHomDef_34) (aux_sym_8147 : aux_sym_6671.N.auxDef_9151) : AuxNs1671.R.algHomDef_249 := by
  intro D C ζ hz m₀ n N e M B K _ _ _ j Ψ t b c₀ p hp aux_sym_3759 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_step_15726
  intro hb hB lt fr hψ
  have h0 : Ψ ⊆ h_step_15726 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  have h2 : ∀ ψ ∈ h_step_15726, aux_sym_10453 t (N * ψ) B := fun ψ h => ((@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ h)).elim
    (fun h => by rw [h, mul_zero]; exact aux_sym_4729.AuxNs2420.aux_lem_19612 hB) (hψ _)
  have h3 : h_step_15726.card ≤ B := hΨ ▸ (@Finset.card_insert_le _ _ (_) _).trans (by omega)
  have cr : Fintype.card (Fin (C.r 3)) ≤ B := by rw [Fintype.card_fin]; omega
  obtain ⟨q, hq, eq⟩ := aux_sym_4729.AuxNs2420.eval_eq_zero_of_card_lem hB (T := t) (a := fun c => N * b (some c)) cr fun c => h2 _ (hb _).1
  obtain ⟨W, aux_sym_10046, aux_sym_6327, aux_sym_2422, v0, v1, v2, v3, aux_sym_5719, aux_sym_3314, v6, h_step_35123⟩ := aux_sym_373 hB (N := N) (M := M) (n := n) (by omega) (by omega) (by omega)
  generalize E 1 B = c1 at hq v1
  have x1 := (aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) e).mul .aux_decl_6
  have aux_sym_9368 := x1.mul .aux_decl_6
  have aux_sym_2778 := (aux_sym_9368.add .aux_decl_6).add (aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) (c1 + N * M + 1))
  have aux_sym_7014 := (aux_sym_2778.aux_sym_638.aux_sym_638.add (aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) 1)).add (((((aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) (n ^ n)).mul aux_sym_2778).pow
    (Fintype.card (Fin (C.r 3)))).mul aux_sym_2778).pow 2)
  have aux_sym_9616 := (aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) m₀).mul .aux_decl_6
  have h4 := ((((aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) (N * M)).add (aux_sym_4729.AuxNs2420.aux_sym_360.aux_decl_6.pow B)).add (x1.add (aux_sym_9368.mul aux_sym_9368))).add
    ((aux_sym_9616.mul aux_sym_9616).mul (((aux_sym_7014.mul aux_sym_7014).mul (aux_sym_7014.mul aux_sym_7014)).add ((aux_sym_7014.add (aux_sym_4729.AuxNs2420.aux_sym_360.const (X := W) 1)).mul aux_sym_7014)))).ex aux_sym_2422
  rw [aux_sym_5719] at h4
  generalize E 9 B = aux_sym_9575 at aux_sym_3314 h_step_35123
  refine fun a m I s s' x k _ y P 𝒬 tow hI ht' loc aux_sym_6792 z0 r1 r2 aux_sym_1252 hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl aux_sym_10151 => ?_⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  obtain ⟨𝓔, g1, g2⟩ := aux_sym_23 hB j h_step_15726 ht.1 (fun r => h0 (tow.2.1 r)) h3 aux_sym_3759 (by omega) h2
  rw [v6] at g1
  replace h4 := h4 (P + Y) (by omega)
  obtain ⟨L, _, _, _, i, J, T, hT, aux_sym_5952, mon, tr⟩ := aux_sym_7565 ht j fun r => e * Nat.card Λ.G * a (t r)
  have aux_sym_2850 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ aux_sym_2850
  have ju : ∀ o, J (i (b o) / M) = aux_sym_9717 C ζ I.c₀ p o := fun o => by
    rw [map_div₀, aux_sym_5952, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := eval_eq_zero_of_ring_hom_complex_lem Λ hp p0 J fun c => ju (some c)
  have aux_sym_3776 : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have aux_sym_4936 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e aux_sym_3776) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, aux_sym_8663, aux_sym_1726⟩ := alg_hom_finset_eq_zero_lem hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (aux_lem_9130 hq' (by omega)) (aux_lem_9130 hq (by omega)) (mul_pos aux_sym_3759 M0) (aux_lem_19769 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((aux_sym_4240.aux_sym_353 _).pow _).mul (aux_sym_4240.aux_sym_353 _)).mono (by have := aux_sym_4936 (ha _ (tow.2.1 r)).le; omega) (by simpa using aux_le_lem_8195 _),
        mul_mem (pow_mem (aux_sym_2301 T _) _) (aux_sym_2301 T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show aux_sym_1037 (fun r => i (t r)) = i.comp (aux_sym_1037 t) from RingHom.ext fun f => (aeval_eq_of_ring_hom_lem_2 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 aux_sym_8663 aux_sym_1726
  generalize aux_sym_5944 : aux_sym_638 (aux_sym_638 Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at aux_sym_1726
  have S : AuxStruct23 Λ I.c₀ p Ψ t N e M ((N * M) ^ aux_sym_638 Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (aux_sym_1726 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (aux_sym_1037 T) (((N * M) ^ aux_sym_638 Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (aux_sym_1726 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := mvpoly_poly_eq_zero_lem_7 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos aux_sym_3759 M0) _).ne')
      (sub_ne_zero.2 h)) (aux_lem_22566 this.1 (by omega)) ((card_le_of_alg_hom_finset_lem_2 hT this.2).trans (by omega))
    exact ⟨N', aux_sym_6438, aux_sym_6135, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 aux_sym_6544 using key
  obtain ⟨NF, aux_sym_1305, f1, f2⟩ := fr l Y Λ aux_sym_10151 p hp _ p0
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos aux_sym_3759 M0) aux_sym_1305) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    aux_lem_19769 (aux_le_lem_10267 (aux_le_lem_10267 (aux_le_lem_10267 Nat.lt_two_pow_self.le (aux_lem_19769 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) B)))
      (aux_le_lem_10267 (aux_lem_19769 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e aux_sym_3776)) (aux_le_lem_963 (aux_sym_4936 le_rfl))))
      (aux_lem_19769 (card_prod_le_lem_8 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v aux_sym_1814 => ⟨0, fun h_step_47882 O h _ nd hO => ?_⟩⟩
  obtain ⟨aux_sym_2416, aux_sym_9490, π, j', aux_sym_3336, aux_sym_4410, aux_sym_4648, h_step_39768, aux_sym_2875⟩ := hQ h_step_47882 h
  rw [← hO] at aux_sym_2416 aux_sym_9490 aux_sym_4648 h_step_39768 aux_sym_2875
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy aux_sym_10448
  replace aux_sym_10448 : ∀ f, AuxNs30 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    aux_sym_10448 f a ((aeval_eq_of_ring_hom_lem_2 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := aux_sym_5049 hO nd
  have aux_sym_692 := aux_lem_24080 (dvd_mul_right _ _) u
  have ub := aux_lem_24080 (dvd_mul_right _ _) aux_sym_692
  have aux_sym_10152 := aux_lem_24080 (dvd_mul_left _ _) aux_sym_692
  have aux_sym_1904 := aux_lem_24080 (dvd_mul_right _ _) ub
  have aux_sym_7014 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have aux_sym_9569 : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow] at h; exact h
  have aux_sym_5336 : ∀ f : MvPolynomial h_step_15726 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    g2 F G.j _ fun f hf => (aeval_rename _ _ _).symm.trans (aux_sym_10448 (rename (fun ψ : h_step_15726 => s ψ) f)
      (aux_sym_4729.AuxNs2420.aux_lem_27216 _ (aux_sym_2248 (g1 f hf).1 (by omega))) ((aeval_rename _ _ _).trans (r1 f (g1 f hf).2)))
  clear g1 g2
  have aux_sym_5555 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using aux_sym_10448 _ (aux_sym_2248 (aux_lem_26662 (aux_sym_2248 (aux_sym_10128 (s (b o))) (Nat.le_add_left 1 M)) (aux_lem_8308
        (mvpoly_lem_190 (n := M) Nat.lt_two_pow_self.le) (aux_sym_10128 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have aux_sym_3657 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using aux_sym_10448 _ ((((aux_sym_4958.X (s (t r))).mono (by omega) le_rfl).aux_sym_60 ((((aux_sym_4958.X I.z).pow (a (t r))).mul
        (aux_sym_4958.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using aux_le_lem_115 (a := 1) (b := P) (by omega))) (by simp [aux_sym_1252])
  have aux_sym_9236 : ∀ z, V z ∈ aux_decl_700 fun o => i (b o) / M := fun z => mem_of_ring_hom_lem_35 (.id L)
    (fun c => aux_mem_lem_689 (fun o => i (b o) / M) (some c)) (aux_iff_lem_1957.2 ⟨q', hq'.1, (hV z).2⟩)
  have aux_sym_4183 : ξ I.z ≠ 0 := fun h => aux_sym_7014 ((hy _).symm.trans (by rw [h, aux_sym_290]))
  obtain ⟨φ, g, aux_sym_6713, g1, g2, aux_sym_8244, aux_sym_10718⟩ := S.aux_sym_283 tr h0 (fun o => ⟨(hb o).1, hu o⟩) aux_sym_9236 G ok aux_sym_4183 aux_sym_5336 aux_sym_5555 aux_sym_3657
  obtain ⟨q'', V', hq'', hV'⟩ := eval_eq_zero_of_ring_hom_complex_lem Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.aux_sym_4537 aux_sym_6922 aux_sym_939 pu aux_sym_8147 loc aux_sym_1814 lp aux_sym_7014 aux_sym_2416 (fun ψ h => ⟨(aux_sym_9490 ψ h).1.le, aux_sym_9569 (aux_sym_9490 ψ h).2⟩) ((aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O _ _).1 aux_sym_4648)
    (fun z h c => (aux_sym_9078.aux_sym_6397.comap_lem_5 O _ _ _).1 (h_step_39768 ⟨z, h⟩ ((aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O _ _).2 c))) (aux_sym_9569 aux_sym_2875)
    (Nat.not_dvd_of_pos_of_lt aux_sym_3336 (by omega)) f2 ?_ (aux_lem_24080 (dvd_mul_right _ _) aux_sym_10152) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g aux_sym_6713 g1 g2 aux_sym_8244 aux_sym_10718
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, aux_sym_1904, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, aux_lem_24080 (dvd_mul_right _ _) aux_sym_1904, aux_lem_24080 (dvd_mul_left _ _) aux_sym_10152, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := aux_sym_6544 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ aux_lem_24080 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact mem_of_ring_hom_lem_35 (.id F) (fun c => aux_mem_lem_689 ξ _) (aux_iff_lem_1957.2 ⟨q'', hq''.1, (hV' z).2⟩)
end aux_sym_6671.H.AuxNs5354.AuxNs5273
