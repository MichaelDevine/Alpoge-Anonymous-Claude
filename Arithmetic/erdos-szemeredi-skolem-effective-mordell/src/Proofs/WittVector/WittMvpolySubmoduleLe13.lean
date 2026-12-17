module

public import Proofs.WittVector.WittMvpolyPoly42

public section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 pull AuxNs210 wittDef_12)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem aux_sym_6652 {g g' : ℝ} (h : g ≤ g') : submoduleDef_45 p dep K ω g ≤ submoduleDef_45 p dep K ω g' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_mem_lem_2416 {g : ℝ} (hg : 0 ≤ g) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω g := by
  have h := aux_mem_lem_1507 (p := p) (ω := ω) (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact aux_sym_6652 hg h

private theorem mem_of_submodule_lem_24 {H : Submodule K (AuxStruct4 K dep)} {g : ℝ} (hg : 0 ≤ g) {x : AuxStruct4 K dep}
    (hx : x ∈ H) : x ∈ H * submoduleDef_45 p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (aux_mem_lem_2416 (p := p) (ω := ω) hg)

private theorem of_submodule_lem_3 {H : Submodule K (AuxStruct4 K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * submoduleDef_45 p dep K ω g ≤ H * submoduleDef_45 p dep K ω g' :=
  mul_le_mul' le_rfl (aux_sym_6652 h)

private theorem mem_of_submodule_lem_61 {H : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {g g' : ℝ}
    (hx : x ∈ H * submoduleDef_45 p dep K ω g) (hy : y ∈ submoduleDef_45 p dep K ω g') :
    x * y ∈ H * submoduleDef_45 p dep K ω (g + g') := by
  have h : H * submoduleDef_45 p dep K ω g * submoduleDef_45 p dep K ω g' ≤ H * submoduleDef_45 p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem prod_mem_lem_31 {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → AuxStruct4 K dep}, (∀ i, a i ∈ submoduleDef_45 p dep K ω c) →
      ∏ i, a i ∈ submoduleDef_45 p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact aux_mem_lem_2416 le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact aux_sym_3570 (ha 0) (prod_mem_lem_31 fun i => ha i.succ)

private theorem prod_mem_lem_6 {H : Submodule K (AuxStruct4 K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → AuxStruct4 K dep},
      (∀ i, a i ∈ submoduleDef_45 p dep K ω c ∧ b i ∈ submoduleDef_45 p dep K ω c ∧ a i - b i ∈ H * submoduleDef_45 p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * submoduleDef_45 p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact mem_of_submodule_lem_61 (h 0).2.2 (prod_mem_lem_31 fun i => (h i.succ).1)
    · exact mem_of_submodule_lem_61 (prod_mem_lem_6 fun i => h i.succ) (h 0).2.1

end degrees

section aux_sym_6286
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_25 {S : Type} [CommRing S] [Algebra K S] (z : aux_sym_3628 p L S) (l : L) :
    ev K (fun _ : L => 2) z ((aux_sym_3790 p _ K l).coeff 0) = (z l).coeff 0 :=
  aux_lem_23598 z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem aux_lem_25201 (l : L) :
    aux_sym_2528 p (fun _ : L => 2) K (X l) = (aux_sym_3790 p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [aux_sym_2528]

private theorem eq_of_coeff_lem_3 (ω : L → ℝ) (l : L) {a : aux_sym_87 fun _ : L => 2}
    (ha : a ∈ ((aux_sym_3790 p (fun _ : L => 2) K l).coeff 0 ^ p).support) : aux_sym_377 p ω a = ω l := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_384 (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (aux_sym_3790 p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst aux_sym_6589
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold aux_sym_377
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst aux_sym_6589
  simp only [aux_sym_3308]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem aux_mem_lem_2213 (ω : L → ℝ) (l : L) :
    aux_sym_2528 p (fun _ : L => 2) K (X l) ∈ submoduleDef_45 p _ K ω (ω l) := by
  rw [aux_lem_25201]
  exact aux_sym_6919.2 fun a ha => (eq_of_coeff_lem_3 ω l ha).le

private theorem coeff_mem_lem_10 {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ aux_sym_8787 p K 2 k r := by
  have hle : (aux_sym_3790 p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ submoduleDef_45 p _ K 1 k :=
    aux_sym_6919.2 fun a ha => (eq_of_coeff_lem_3 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have aux_sym_1561 : (aux_sym_3790 p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ submoduleDef_52 p _ K 1 1 :=
    aux_iff_lem_1923.2 fun a ha => (eq_of_coeff_lem_3 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨aux_sym_1561, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, coeff_eq_lem_25]

private theorem aux_le_lem_3350 {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    aux_sym_8787 p K 2 k r ≤ aux_sym_8787 p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_sym_6652 (by exact_mod_cast h)))

variable [CharP K p]

private theorem mvpoly_mem_lem_10 (hCF : mvpolyPrimeCoeffDef_20) (F : MvPolynomial L ℤ) :
    aux_sym_2528 p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ submoduleDef_45 p _ K 1 F.totalDegree := by
  obtain ⟨aux_sym_8921, h_step_36098, -⟩ := hCF p K L F
  have h := aux_mem_lem_1507 (aux_sym_8921 F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← h_step_36098]
  change (wittMvpolyAevalDef_2 p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end aux_sym_6286

private theorem aux_le_lem_9339 {G G' : ℕ → ℕ} (hL : aux_sym_5167.V.aux_sym_7037.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have aux_sym_5406 : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ aux_sym_5406
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section aux_sym_8607
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem mem_of_submodule_lem_104 {Q : Type} {dep : Q → ℕ} {H : Submodule K (AuxStruct4 K dep)}
    {a e k aux_sym_9789 : ℕ} {aux_sym_4881 aux_sym_10622 aux_sym_1348 U aux_sym_8594 Y B : AuxStruct4 K dep}
    (h_step_22058 : aux_sym_4881 ∈ submoduleDef_45 p dep K 1 1) (h_step_35465 : aux_sym_10622 ∈ submoduleDef_45 p dep K 1 1) (hxu : aux_sym_8594 ∈ submoduleDef_45 p dep K 1 1)
    (h_step_41706 : aux_sym_1348 ∈ submoduleDef_45 p dep K 1 aux_sym_9789) (hY : Y ∈ submoduleDef_45 p dep K 1 k) (hB : B ∈ submoduleDef_45 p dep K 1 k)
    (h₀ : aux_sym_4881 - aux_sym_10622 * aux_sym_1348 ∈ H) (h₁ : U - aux_sym_8594 ^ a * aux_sym_4881 ^ e ∈ H)
    (hK : aux_sym_1348 ^ e * (Y - aux_sym_8594 ^ a * B) ∈ H * submoduleDef_45 p dep K 1 k) :
    aux_sym_4881 ^ e * Y - U * B ∈ H * submoduleDef_45 p dep K 1 (e * (1 + aux_sym_9789) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + aux_sym_9789 := by positivity
  have hE : (e : ℝ) ≤ e * (1 + aux_sym_9789) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
    (Nat.cast_nonneg aux_sym_9789 : (0 : ℝ) ≤ aux_sym_9789)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have aux_sym_5406 : aux_sym_4881 ^ e - (aux_sym_10622 * aux_sym_1348) ^ e ∈ H * submoduleDef_45 p dep K 1 (e * (1 + aux_sym_9789)) := by
    have h := prod_mem_lem_6 (m := e) (a := fun _ => aux_sym_4881) (b := fun _ => aux_sym_10622 * aux_sym_1348) fun _ =>
      ⟨aux_sym_6652 (by linarith [(Nat.cast_nonneg aux_sym_9789 : (0 : ℝ) ≤ aux_sym_9789)]) h_step_22058, aux_sym_3570 h_step_35465 h_step_41706,
        mem_of_submodule_lem_24 hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - aux_sym_8594 ^ a * B ∈ submoduleDef_45 p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (aux_sym_6652 (by linarith) hY) ?_
    simpa using aux_sym_3570 (aux_mem_lem_1507 hxu a) hB
  have key : aux_sym_4881 ^ e * Y - U * B = (aux_sym_4881 ^ e - (aux_sym_10622 * aux_sym_1348) ^ e) * (Y - aux_sym_8594 ^ a * B) +
      aux_sym_1348 ^ e * (Y - aux_sym_8594 ^ a * B) * aux_sym_10622 ^ e - (U - aux_sym_8594 ^ a * aux_sym_4881 ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact of_submodule_lem_3 (by linarith) (mem_of_submodule_lem_61 aux_sym_5406 hdiff)
  · exact of_submodule_lem_3 (by linarith) (mem_of_submodule_lem_61 hK (aux_mem_lem_1507 h_step_35465 e))
  · exact of_submodule_lem_3 (by linarith) (mem_of_submodule_lem_61 (mem_of_submodule_lem_24 le_rfl h₁) hB)

variable [CharP K p]

private theorem le_of_mvpoly_aeval_lem_3 [Finite ι] (hCF : mvpolyPrimeCoeffDef_20) (h_step_50015 : wittDef_12 p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : aux_sym_3628 p κ' (AuxNs536 K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => aux_sym_3790 p _ K (f l)) (ρ b)) (k : ℕ) :
    (submoduleDef_32 p K ρ k).map (pull p K 2 f).toLinearMap ≤ aux_sym_8787 p K 2 k r' * submoduleDef_45 p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [submoduleDef_32, Submodule.map_mul]
  refine mul_le_mul' ((h_step_50015 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (h_step_50015 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => aux_sym_3790 p _ K (f l)) j hj

private theorem coeff_of_mvpoly_aeval_lem (hCF : mvpolyPrimeCoeffDef_20) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : aux_sym_3628 p ((κ ⊕ Fin 2) × Fin d) (AuxNs536 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => aux_sym_3790 p _ K (l, q.2)) (mvpolyDef_226 ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      aux_sym_2528 p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (mvpolyDef_226 ρ E u a e q))) := by
  rw [hr', show (fun l => aux_sym_3790 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    aux_sym_3790 p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem mvpoly_mem_of_aeval_lem [Finite ι] (hCF : mvpolyPrimeCoeffDef_20) (h_step_50015 : wittDef_12 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : aux_sym_3628 p ((κ ⊕ Fin 2) × Fin d) (AuxNs536 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => aux_sym_3790 p _ K (l, q.2)) (mvpolyDef_226 ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : AuxNs536 K 2 ι}
    (hY : Y ∈ submoduleDef_45 p _ K 1 k) (hB : B ∈ submoduleDef_45 p _ K 1 k)
    (hK : aux_sym_9980 p K E ^ e * (Y - aux_sym_9980 p K (X u) ^ a * B) ∈ submoduleDef_32 p K ρ k) :
    aux_sym_2528 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
            aux_sym_2528 p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      aux_sym_8787 p K 2 k' r' * submoduleDef_45 p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with h_step_3303
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := h_step_50015 f hf
  have h_step_41706 : pull p K 2 f (aux_sym_2528 p _ K (map (Int.castRingHom K) E)) =
      aux_sym_2528 p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (aux_sym_2528 p _ K (X u)) = aux_sym_2528 p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have aux_sym_3753 : ∀ l, aux_sym_2528 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ submoduleDef_45 p _ K 1 1 :=
    fun l => aux_mem_lem_2213 1 l
  have aux_sym_6640 : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine mem_of_submodule_lem_104 (aux_sym_3753 _) (aux_sym_3753 (.inr 0, i)) (hxu ▸ aux_sym_3753 _)
    (hP.1 1 _ _ (mvpoly_mem_lem_10 hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [h_step_41706]
    convert coeff_mem_lem_10 r' (.inr 0, i) aux_sym_6640 using 1
    rw [coeff_of_mvpoly_aeval_lem hCF r' hr']
    simp [mvpolyDef_226]
  · rw [hxu]
    convert coeff_mem_lem_10 r' (.inr 1, i) aux_sym_6640 using 1
    rw [coeff_of_mvpoly_aeval_lem hCF r' hr']
    simp [mvpolyDef_226]
  · have h := le_of_mvpoly_aeval_lem_3 hCF h_step_50015 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (aux_le_lem_3350 r' (by omega)) le_rfl h

end aux_sym_8607

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem submodule_prod_mem_of_mvpoly_lem (hCF : mvpolyPrimeCoeffDef_20) (h_step_50015 : wittDef_12 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : aux_sym_3628 p ((κ ⊕ Fin 2) × Fin d) (AuxNs536 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => aux_sym_3790 p _ K (l, q.2)) (mvpolyDef_226 ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → AuxNs536 K 2 ι)
    (h_step_49671 : ∀ i, Y i ∈ submoduleDef_45 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ submoduleDef_45 p _ K 1 k ∧ B i ∈ submoduleDef_45 p _ K 1 k ∧
      aux_sym_9980 p K E ^ e * (Y i - aux_sym_9980 p K (X u) ^ a * B i) ∈ submoduleDef_32 p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, aux_sym_2528 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      submoduleDef_45 p _ K 1 k' ⊓ submoduleDef_45 p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, aux_sym_2528 p _ K (X (.inr 2, i))) ^ 1} ⊔ aux_sym_8787 p K 2 k' r') *
          submoduleDef_45 p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with h_step_3303
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_3753 : ∀ l, aux_sym_2528 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ submoduleDef_45 p _ K 1 1 :=
    fun l => aux_mem_lem_2213 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ submoduleDef_45 p _ K 1 k :=
    fun i => (h_step_50015 _ (hf i)).1 1 _ _ (h_step_49671 i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ submoduleDef_45 p _ K 1 k :=
    fun i => (h_step_50015 _ (hf i)).1 1 _ _ (h_step_49671 i).2.2.1
  have hA : ∀ i, aux_sym_2528 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ submoduleDef_45 p _ K 1 c :=
    fun i => aux_sym_6652 (g := e + k) (by linarith)
      (by simpa using aux_sym_3570 (aux_mem_lem_1507 (aux_sym_3753 (.inr 1, i)) e) (hY' i))
  have h_step_16121 : ∀ i, aux_sym_2528 p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ submoduleDef_45 p _ K 1 c :=
    fun i => aux_sym_6652 (by linarith) (aux_sym_3570 (aux_sym_3753 _) (hB' i))
  have hdiff := prod_mem_lem_6 (H := aux_sym_8787 p K 2 k' r') fun i => ⟨hA i, h_step_16121 i,
    mvpoly_mem_of_aeval_lem hCF h_step_50015 r' hr' (by omega) i (h_step_49671 i).2.1 (h_step_49671 i).2.2.1 (h_step_49671 i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact aux_sym_6652 (by nlinarith) (prod_mem_lem_31 hA)
  · have h_step_26793 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := prod_mem_lem_31 (c := e * τ (.inr 1) + γ') fun i =>
      aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((h_step_50015 _ (hf i)).1 (fun q => τ q.1) _ _ ((h_step_26793 i).symm ▸ (h_step_49671 i).1))
    exact aux_sym_6652 (by linarith) h
  · have h₁ : ∏ i, aux_sym_2528 p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, aux_sym_2528 p _ K (X (.inr 2, i))) ^ 1} ⊔ aux_sym_8787 p K 2 k' r') *
          submoduleDef_45 p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, aux_sym_2528 p _ K (X (.inr 2, i))) ^ 1} *
          submoduleDef_45 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, aux_sym_2528 p _ K (X (.inr 2, i))) ^ 1} ⊔ aux_sym_8787 p K 2 k' r') *
            submoduleDef_45 p _ K 1 k' :=
        mul_le_mul' le_sup_left (aux_sym_6652 (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (prod_mem_lem_31 hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, aux_sym_2528 p _ K (X (.inr 2, i))) ^ 1})) (aux_sym_6652 (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem aux_lem_6238 : auxDef_465 := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B h_step_49671 hγ
  have h_step_50015 : wittDef_12 p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((aux_le_lem_9339 hL g).trans hk')
    gcongr <;> omega
  simp only [aux_sym_5167.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact submodule_prod_mem_of_mvpoly_lem hCF h_step_50015 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B h_step_49671 hγ

end aux_sym_5167.aux_sym_3096.aux_sym_7037
