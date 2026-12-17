import Proofs.IntermediateField.IntermediateFieldMvpolyPolyExists6
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs991
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H.AuxNs6496 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800
open aux_sym_9078.F (aux_sym_138)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem aux_lem_27992 {f : ℕ → ℕ} (k : ℕ) (h : aux_sym_787.aux_sym_5800 f) : aux_sym_787.aux_sym_5800 fun X => f X ^ k := aux_sym_9078.aux_sym_3096.aux_sym_5800.pow k h
theorem aux_lem_18375 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (aux_sym_1037 w) a = 0) : p.eval₂ (aux_sym_1037 fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, aux_sym_1037 w (p.coeff k) ∈ A := fun k => aux_sym_8037 A hw _
  rw [← aux_sym_290 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, sum_lem_4 φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [aux_lem_585 φ (m k) (pow_mem ha k), aux_lem_531 φ ha]; exact congrArg (· * _) (aux_sym_10227 φ hw _).symm
theorem mem_of_ring_hom_lem_23 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ aux_decl_700 w) :
    val φ a ∈ aux_decl_700 fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := aux_iff_lem_1957.1 h
  aux_iff_lem_1957.2 ⟨p, m, aux_lem_18375 φ hw ha e⟩
theorem eq_of_ring_hom_lem_129 {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem aux_lem_24080 {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem card_prod_le_lem_8 {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem aux_sym_113 {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (aux_sym_787.aux_sym_5800.const (Fintype.card ι)).mul (aux_lem_27992 (Finset.univ.sup c) aux_sym_787.aux_sym_5800.aux_decl_6)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 aux_sym_6544 using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, aux_lem_19769 (card_prod_le_lem_8 fun i => aux_lem_19769 (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), aux_sym_6544 i⟩⟩

variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : aux_sym_3583 D.n ℝ}
abbrev aux_sym_9717 (C : D.AuxNs171) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : aux_sym_3583 D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (aux_sym_138 (C.θ 3) c₀ x)
theorem aeval_eq_of_ring_hom_lem_2 (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (aux_sym_1037 w)) (g := aux_sym_1037 fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [aux_sym_1037]) f
theorem spec (hm : mvpolyOptionAevalDef_5) (hz : aux_sym_2361 C ζ) (Λ : aux_sym_899 C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = aux_sym_9717 C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (aux_sym_1112 : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = aux_sym_9717 C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.aux_sym_8248 g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [aeval_eq_of_ring_hom_lem_2, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← aux_sym_290 φ, ← z, aux_sym_10227 φ (Sum.forall.2 ⟨m1, aux_sym_1112⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem eval_eq_zero_of_ring_hom_complex_lem [IsAlgClosed K] (Λ : aux_sym_899 C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = aux_sym_138 (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), mvpolyPolyCoeffDef_5 q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (aux_sym_1037 u) (V a) = 0 := by
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Λ.small c₀
  have e : j.comp (aux_sym_1037 u) = aux_sym_1037 (aux_sym_138 (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_1037, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (aux_sym_1037 u))).mem_range_of_isRoot (aux_sym_1323.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact aux_sym_1492 p hp p0 a)
  exact ⟨q, V, aux_sym_1323, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact aux_sym_1492 p hp p0 a)⟩⟩
theorem aux_decl_955 (Λ : aux_sym_899 C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem aux_lem_26172 (hm : mvpolyOptionAevalDef_5) (aux_sym_9136 : auxDef_6409) (hz : aux_sym_2361 C ζ) (m : ℕ) (G : aux_sym_1905 (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = aux_sym_9717 C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, aux_sym_899 C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : aux_sym_4464 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = aux_sym_9717 C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← aeval_eq_of_ring_hom_lem_2, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := aux_lem_12302 fun c => G.int (some (some c))
  obtain ⟨c2, aux_sym_9136⟩ := aux_sym_9136 G.n
  have y := (aux_sym_787.aux_sym_5800.aux_decl_6.add (aux_sym_787.aux_sym_5800.const c1)).add (aux_sym_787.aux_sym_5800.const G.M)
  obtain ⟨e, he⟩ := (aux_sym_787.aux_sym_5800.const G.M).add ((aux_sym_787.aux_sym_5800.aux_decl_6.mul aux_sym_787.aux_sym_5800.aux_decl_6).mul (aux_lem_27992 c2 (((aux_sym_787.aux_sym_5800.const (m + 2)).add
    ((aux_lem_21423 (aux_lem_21423 y)).add (aux_sym_787.aux_sym_5800.const 1))).add (aux_lem_27992 m (aux_lem_27992 2 (aux_sym_787.aux_sym_5800.mul (aux_lem_27992 (Fintype.card (Fin (C.r 3)))
      ((aux_sym_787.aux_sym_5800.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := eval_eq_zero_of_ring_hom_complex_lem Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := alg_hom_finset_eq_zero_lem G.bas (Y := Y + c1 + G.M) (aux_lem_9130 hq' (by omega)) (aux_lem_9130 hq (by omega)) G.pos
    (aux_lem_19769 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(aux_sym_4240.aux_sym_353 i).mono (by omega) (aux_le_lem_8195 _), aux_sym_2301 _ i⟩) eq
  dsimp only at he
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

theorem aux_decl_202 (aux_sym_9531 : auxDef_4192) : auxDef_2678 := by
  intro eqn hm aux_sym_9136 D C ζ hz m
  choose ℒ l1 aux_sym_1247 aux_sym_2187 using fun w : Fin (C.r 3) × C.𝒯 3 => aux_sym_6499 aux_sym_9531 hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = aux_sym_9717 C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := aux_sym_113 fun i : Σ w, ℒ w => aux_lem_26172 (c₀ := i.1.1) hm aux_sym_9136 hz m i.2.1 (aux_sym_1247 _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((aux_sym_1247 _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((aux_sym_1247 _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = aux_sym_9717 C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := aux_sym_2187 (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ x c)⁻¹ (aux_sym_9717 C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, aux_sym_6544⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine aux_sym_6544 x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (aux_lem_24080 n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (aux_sym_10118 (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end aux_sym_6671.H.AuxNs991
