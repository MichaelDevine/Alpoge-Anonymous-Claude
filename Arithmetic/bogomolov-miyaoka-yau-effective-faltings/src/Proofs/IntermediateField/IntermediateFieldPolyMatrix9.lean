module
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix11
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq5

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, aux_sym_6047 (k o) (K o)] {σ : AuxNs38}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.aux_sym_4509 → B[X][Y]}

namespace AuxNs38

omit [∀ o, CharZero (k o)] in
private theorem sum_of_poly_lem {R : Type} [CommRing R] (N' : σ.aux_sym_4509 → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × auxDef_43 d → R) :
    ∑ l : Fin 2 × auxDef_43 d, T l • (σ.auxDef_9070 N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.auxDef_9070 N' (σ.base b) d (aux_decl_762 fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [poly_sum_eq_lem, auxDef_9070, sum_eq_of_poly_finset_lem_3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem of_poly_lem_151 {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.aux_sym_4509 → F[X][Y]} (h : σ.AuxNs1586 x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.auxDef_6814 x y G' N' c j / σ.auxDef_6814 x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.aux_ne_zero_lem_912.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [auxDef_6814, polyDef_167, aux_sym_10157, e, zero_div]
  simp only [auxDef_6814, polyDef_167, aux_sym_10157]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem of_poly_ring_hom_lem_6 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.aux_sym_4509 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.AuxNs260 G' N' c w u u') :
    σ.AuxNs260 (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [AuxNs260, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    of_poly_ring_hom_lem_16, of_poly_ring_hom_lem_34, of_poly_ring_hom_lem_7] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem of_poly_lem_59 (hB : AuxNs52 ev) {G' : σ.Γ → B[X][Y]} {N' : σ.aux_sym_4509 → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.aux_decl_918).Monic)
    (h : ∀ o, σ.AuxNs260 (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.AuxNs260 G' N' c w u u' := by
  refine hB.aux_sym_148 hG fun o => ?_
  have := h o
  simpa only [AuxNs260, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    of_poly_ring_hom_lem_16, of_poly_ring_hom_lem_34, of_poly_ring_hom_lem_7] using this

omit [∀ o, CharZero (k o)] in
private theorem eq_of_ring_hom_lem_179 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (aux_decl_703 R n a).map (mapRingHom f) = aux_decl_703 S n a := by
  simp [aux_decl_703]

theorem AuxNs6811.aux_sym_1234 (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.polyDef_25 ev ξ υ G 40 (u j)) ∧
      G σ.aux_decl_918 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.aux_decl_918 0) ^ 9 +
        u 1 * (N (σ.s σ.aux_decl_918 0) ^ 8 * derivative (G σ.aux_decl_918) ^ (4 * σ.auxDef_1669))) := by
  obtain ⟨u, hu, hdvd⟩ := h.aux_lem_5800 hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.aux_decl_918 0) ^ 9, N (σ.s σ.aux_decl_918 0) ^ 8 * derivative (G σ.aux_decl_918) ^ (4 * σ.auxDef_1669)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).aux_sym_1234
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).aux_lem_30649.aux_ne_zero_lem_912.2.2
      simp only [auxDef_6814, polyDef_167, aux_sym_10157] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.aux_decl_918)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.auxDef_1669)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.aux_decl_918 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.auxDef_1669)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.aux_decl_918 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.auxDef_1669)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem AuxNs6811.aux_lem_16577 (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev)
    (hN : ∀ s, AuxNs5989 (σ.wt s * σ.auxDef_1669 ^ 2) (N s)) (hinf : σ.auxDef_10965 G N) :
    ∃ x : σ.AuxInd2 → B, Core x ∧ aux_sym_4716 x = G ∧ polyDef_198 x = N := by
  classical
  have h_step_16576 := fun c => h.aux_decl_332 hB c
  have hreg : ∀ s, σ.polyDef_25 ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose h_step_26408 h_step_33520 using fun c s => h.aux_lem_1342 hB c (σ.aux_sym_1698 s) (hreg s)
  let aux_sym_8269 : ∀ c s, auxDef_43 (σ.wt s * σ.auxDef_1669 ^ 2) → B := fun c s =>
    if c = σ.aux_decl_918 then polyCoeffDef_55 _ (N s) else h_step_26408 c s
  have h_step_51901 : ∀ s, aux_decl_762 (aux_sym_8269 σ.aux_decl_918 s) = N s := fun s => by
    simp only [aux_sym_8269, ↓reduceIte]
    exact eq_of_poly_coeff_lem_6 (hN s)
  have hT : ∀ c s, σ.AuxNs260 G N c (σ.wt s) (N s) (aux_decl_762 (aux_sym_8269 c s)) := by
    intro c s
    by_cases hc : c = σ.aux_decl_918
    · rw [hc, h_step_51901]
      exact of_poly_lem_59 hB (h_step_16576 _).1 fun o => ((h o).aux_lem_30649.iff_of_poly_lem_16 σ.aux_decl_918 _
        ((hN s).map _)).2 ((h o).aux_lem_30649.eq_of_poly_lem_304 _ _).symm
    · simp only [aux_sym_8269, hc, ↓reduceIte]
      exact h_step_33520 c s
  have aux_sym_1515 : ∀ o c s, σ.polyDef_167 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.polyDef_134 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((aux_decl_762 (aux_sym_8269 c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).aux_lem_30649.iff_of_poly_lem_16 c _ ((aux_lem_3817 _).map _)).1 (of_poly_ring_hom_lem_6 _ (hT c s))
  have hunit : ∀ c, ∃ A : auxDef_43 (σ.auxDef_1669 + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.auxDef_1669 + 1) -
      aux_decl_762 (aux_sym_8269 c (σ.s c 0)) * aux_decl_762 A := by
    intro c
    refine hB.exists_of_poly_linear_map_lem (h_step_16576 c).1 (LinearMap.mulLeft B (aux_decl_762 (aux_sym_8269 c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((aux_decl_762 (aux_sym_8269 c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := aux_sym_1515 o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.polyDef_134 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((aux_decl_762 (aux_sym_8269 c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.aux_sym_8720 c 0)
    have aux_sym_7858 := congrArg (fun w => σ.polyDef_167 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.aux_sym_8720 c 0)
    obtain ⟨V, hV, h_step_37899⟩ := (h o).poly_exists_lem_2 c
      (u := (aux_decl_762 (aux_sym_8269 c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [auxDef_6814]
        rw [← aux_sym_7858, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using h_step_37899
  have hirr : ∀ c, ∃ L : Fin (σ.auxDef_1669 + 1) × Fin (σ.auxDef_1669 - 1) → auxDef_43 (4 * σ.auxDef_1669) → B,
      AuxNs4957 L fun a => aux_decl_533 (G c) (derivative (G c)) (aux_decl_703 B σ.auxDef_1669 a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := h_step_16576 c
    refine hB.exists_of_poly_sum_lem hm hG'
      (fun a => (hG.aux_decl_533 hG.aux_lem_224 (aux_lem_17582 a)).mono ?_) fun o t ht => ?_
    · have := σ.aux_le_lem_2594
      omega
    · simp only [← of_poly_ring_hom_lem_12, eq_of_ring_hom_lem_179, ← derivative_map] at ht
      exact ((h o).aux_sym_7565 c).aux_sym_3472.eq_zero_of_poly_sum_lem ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → auxDef_43 (4 * σ.auxDef_1669 ^ 3) → B,
      AuxNs4957 L fun _ => (N (σ.s c 0) * σ.polyDef_147 G N c) %ₘ G σ.aux_decl_918 := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := h_step_16576 σ.aux_decl_918
    have h4 : ∀ j, AuxNs5989 (4 * σ.auxDef_1669 ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.aux_sym_8720] at this
    refine hB.exists_of_poly_sum_lem hm hG'
      (fun _ => ((h4 0).mul (AuxNs5989.aux_decl_932 (h4 0) (h4 1) (h4 2) (σ.auxDef_1669 - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.auxDef_1669 = m + 1 := ⟨σ.auxDef_1669 - 1, by have := σ.aux_le_lem_2594; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).aux_lem_30649
      have h0 := hp.aux_ne_zero_lem_912.1.aux_iff_lem_739.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).aux_sym_7565 c).aux_ne_zero_lem_223
        rw [← hp.aux_lem_8403 c]
        simp only [polyDef_167, aux_sym_10157, of_poly_ring_hom_lem_34, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × auxDef_43 (3 * σ.auxDef_1669 + 1) → B,
      G σ.aux_decl_918 ∣ N (σ.s (σ.base b) j) ^ (4 * σ.auxDef_1669 + 1) - ∑ b', σ.auxDef_9070 N (σ.base b')
        (3 * σ.auxDef_1669 + 1) (aux_decl_762 fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.polyDef_147 G N (σ.base b')) := by
    intro b j
    refine (hB.aux_lem_15105 (κ := Unit) (fun _ => (h_step_16576 σ.aux_decl_918).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.auxDef_1669 + 1))
      (fun _ (l : Fin 2 × auxDef_43 (3 * σ.auxDef_1669 + 1)) => σ.auxDef_9070 N (σ.base l.1) (3 * σ.auxDef_1669 + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.polyDef_147 G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, h_step_37899⟩ := (h o).poly_sum_exists_lem (σ.base b) j
      refine ⟨fun l => polyCoeffDef_55 _ (A l.1) l.2, fun _ => ?_⟩
      have e := sum_of_poly_lem (d := 3 * σ.auxDef_1669 + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.polyDef_147 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => polyCoeffDef_55 _ (A l.1) l.2
      simp only [eq_of_poly_coeff_lem_6 (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← of_poly_ring_hom_lem_16, ← of_poly_ring_hom_lem_34, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact h_step_37899
    · have := hT' ()
      rwa [sum_of_poly_lem N (fun b' => N (σ.s (σ.base b') 0) * σ.polyDef_147 G N (σ.base b'))] at this
  have hbase : ∀ o, σ.AuxNs1586 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).aux_lem_30649
  have h_step_46079 : G σ.aux_decl_918 ∣ N (σ.s σ.aux_decl_918 1) - C X * N (σ.s σ.aux_decl_918 0) := by
    refine hB.aux_sym_148 (h_step_16576 _).1 fun o => ?_
    apply (hbase o).aux_ne_zero_lem_912.1.aux_iff_lem_739.1
    have e := of_poly_lem_151 (hbase o) σ.aux_decl_918 1
    have hx := (hbase o).fld_1807
    simp only [aux_sym_10431, auxDef_2065] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have h_step_5450 : G σ.aux_decl_918 ∣ N (σ.s σ.aux_decl_918 2) - Y * N (σ.s σ.aux_decl_918 0) := by
    refine hB.aux_sym_148 (h_step_16576 _).1 fun o => ?_
    apply (hbase o).aux_ne_zero_lem_912.1.aux_iff_lem_739.1
    have e := of_poly_lem_151 (hbase o) σ.aux_decl_918 2
    have hy := (hbase o).fld_2242
    simp only [aux_sym_2797, auxDef_13601] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have h_step_32307 : ∀ c, G σ.aux_decl_918 ∣ σ.auxDef_9070 N c σ.auxDef_1669 (G c) := by
    intro c
    refine hB.aux_sym_148 (h_step_16576 _).1 fun o => ?_
    apply (hbase o).aux_ne_zero_lem_912.1.aux_iff_lem_739.1
    rw [← of_poly_ring_hom_lem_16, eq_of_poly_lem_171 (of_poly_lem_151 (hbase o) c 1) (of_poly_lem_151 (hbase o) c 2)
      ((h_step_16576 c).2.2.1.map _)]
    have := ((h o).aux_sym_7565 c).aux_sym_3472.aeval_eq_zero
    simp only [auxDef_2065, auxDef_13601] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose aux_sym_7591 h_step_26368 using hirr
  choose aux_sym_5109 h_step_25519 using hnz
  choose aux_sym_3296 h_step_13241 using hcov
  let x : σ.AuxInd2 → B := fun v => match v with
    | .eqn c q => polyCoeffDef_55 σ.auxDef_1669 (G c) q
    | .num c s q => aux_sym_8269 c s q
    | .unit c q => U c q
    | .cover b j b' q => aux_sym_3296 b j (b', q)
    | .irred c a q => aux_sym_7591 c a q
    | .nonzero c q => aux_sym_5109 c () q
  have hE : aux_sym_4716 x = G :=
    funext fun c => eq_of_poly_coeff_lem_15 (h_step_16576 c).2.1 (h_step_16576 c).2.2.1
  have h_step_16038 : polyDef_198 x = N := funext h_step_51901
  have h_step_8288 : polyDef_45 x = G σ.aux_decl_918 := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, h_step_16038⟩
  · rw [hE]
    exact h_step_26368 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, h_step_16038, h_step_8288]
    exact h_step_25519 c
  · rw [h_step_16038, h_step_8288]
    exact h_step_46079
  · rw [h_step_16038, h_step_8288]
    exact h_step_5450
  · rw [hE, h_step_16038, h_step_8288]
    exact h_step_32307 c
  · rw [hE, h_step_16038]
    exact hT c s
  · rw [hE, h_step_16038, h_step_8288]
    exact h_step_13241 b j
  · rw [hE, h_step_16038]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, aux_sym_6047 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem AuxNs6811.aux_exists_lem_433 {x : σ.AuxInd2 → B} (h : σ.AuxNs6811 ev ξ υ (aux_sym_4716 x) (polyDef_198 x))
    (hB : AuxNs52 ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.aux_sym_4509} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.auxDef_1669 ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.polyDef_112 ev ξ υ (aux_sym_4716 x) o w (polyDef_198 x (f a))) :
    ∃ L : α → auxDef_43 d → B, AuxNs348 x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.aux_decl_332 hB σ.aux_decl_918
  refine hB.exists_of_poly_sum_lem hm hd' (fun a => (aux_lem_11053 x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).aux_lem_30649.aux_ne_zero_lem_912
  have key := (hp.1.iff_of_poly_lem_8 hp.2.1 σ.auxDef_1669 w
    (∑ a, t a • (polyDef_198 x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [sum_eq_of_poly_finset_lem_5] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [polyDef_112, polyDef_167, aux_sym_10157] using key

end AuxNs38

end aux_sym_5167.aux_sym_3096
