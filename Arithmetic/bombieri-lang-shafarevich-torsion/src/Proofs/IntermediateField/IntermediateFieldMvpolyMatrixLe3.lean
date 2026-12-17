import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff4
import Proofs.IntermediateField.IntermediateFieldMod5
import Proofs.Submodule.SubmoduleFinset2
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504.N
open MvPolynomial IntermediateField Set Function Submodule aux_sym_10583 Filter Matrix
noncomputable section
variable {Ω R L : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]
theorem aux_sym_8914 {ι : Type} [Fintype ι] (ψ : R →+* L) (O : ValuationSubring L) (s : ι → R) :
    ∃ e, aux_sym_9734 (O.comap ψ) s = (O.comap ψ).valuation e ∧ ∀ c, O.valuation (c * ψ e) ≤ aux_sym_9734 O (c • (ψ ∘ s)) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by rw [map_zero]; exact le_antisymm (aux_le_lem_5155 isEmptyElim) zero_le', fun c => by simp⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (O.comap ψ).valuation (s i)
  exact ⟨s i, e, fun c => aux_le_lem_2220 (x := c • (ψ ∘ s)) i⟩
theorem move {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] (ψ : R →+* L) (O : ValuationSubring L) {b : ι → R} {X : ι' → ι'' → R}
    {g : R} {s k w : ℕ} (h : (O.comap ψ).valuation g ^ s < max 1 (aux_sym_9734 (O.comap ψ) b) ^ k * ∏ i, aux_sym_9734 (O.comap ψ) (X i) ^ w) {c : ι' → L}
    (z : ∀ i, c i ≠ 0) : O.valuation (ψ g * ∏ i, c i ^ w) ^ s < max 1 (aux_sym_9734 O (ψ ∘ b)) ^ k * ∏ i, aux_sym_9734 O (c i ^ s • (ψ ∘ X i)) ^ w := by
  choose e p q using fun i => aux_sym_8914 ψ O (X i)
  obtain ⟨d, u, v⟩ : ∃ d, max 1 (aux_sym_9734 (O.comap ψ) b) = (O.comap ψ).valuation d ∧ O.valuation (ψ d) ≤ max 1 (aux_sym_9734 O (ψ ∘ b)) := by
    obtain ⟨d, u, v⟩ := aux_sym_8914 ψ O b
    rcases max_choice 1 (aux_sym_9734 (O.comap ψ) b) with t | t
    · exact ⟨1, by rw [t, map_one], by rw [map_one, map_one]; exact le_max_left _ _⟩
    · exact ⟨d, t.trans u, le_max_of_le_right (by simpa using v 1)⟩
  simp only [p, u, ← map_pow, ← map_prod, ← map_mul, aux_sym_158] at h
  rw [map_mul, mul_pow, ← map_pow _ (ψ g), ← map_pow ψ]
  refine (mul_lt_mul_of_pos_right h (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (z i)))) s)).trans_le ?_
  simp only [map_mul, map_pow, map_prod, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine mul_le_mul' (pow_le_pow_left' v k) (Finset.prod_le_prod' fun i _ => le_trans (le_of_eq ?_) (pow_le_pow_left' (q i (c i ^ s)) w))
  rw [map_mul, map_pow, mul_pow, mul_comm, pow_right_comm]
variable [aux_sym_7723 Ω] {Φ : AuxStruct302 ℚ Ω} {ℓ : Fin (Φ.κ + 1) → AuxStruct153 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem aux_eq_lem_9006 (f : R →ₐ[Ω] L) (c : L) (ν : ℕ) : (aux_sym_387 Φ.F)^[ν] (c • (f ∘ x)) = c ^ Φ.δ ^ ν • (f ∘ (aux_sym_387 Φ.F)^[ν] x) := by
  induction ν with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ ν ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, pow_succ Φ.δ, pow_mul]
    exact _root_.funext fun j => (aux_sym_4595 (Φ.aux_sym_2222 j) _ _).trans (congrArg _ (aux_sym_5461 f _ _))
theorem alg_hom_le_lem_17 (z : aux_sym_5085 Φ.I x) (ν : ℕ) : aux_sym_5085 Φ.I ((aux_sym_387 Φ.F)^[ν] x) ∧ span Ω (range ((aux_sym_387 Φ.F)^[ν] x)) ≤ span Ω (range x) ^ Φ.δ ^ ν ∧
    ∀ O : ValuationSubring R, (∀ c : ℚ, algebraMap Ω R (algebraMap ℚ Ω c) ∈ O) → (∀ i, algebraMap Ω R (Φ.b i) ∈ O) →
      aux_sym_9734 O ((aux_sym_387 Φ.F)^[ν] x) = aux_sym_9734 O x ^ Φ.δ ^ ν := by
  induction ν with
  | zero => exact ⟨z, (pow_one _).ge, fun _ _ _ => (pow_one _).symm⟩
  | succ ν ih =>
    rw [iterate_succ_apply', pow_succ Φ.δ, pow_mul]
    exact ⟨aux_lem_8101 ih.1, span_le.2 (range_subset_iff.2 fun j => pow_le_pow_left' ih.2.1 _ (aux_mem_lem_680 _ j)),
      fun O a b => by rw [Φ.aux_sym_5331 R O _ a b ih.1, ih.2.2 O a b, pow_mul]⟩
theorem aux_sym_9917.aux_decl_76 (g : aux_sym_9917 Φ ℓ x) (U : Fin 2 → Submodule Ω R) {Δ : R} {e : ℕ} (z : Δ ≠ 0) (o : 1 ∈ U 0) (u : U 1 = span Ω (range x) * U 0)
    (d : ∀ a ∈ U 0, Δ * a ∈ span Ω (range x) ^ e) : ∃ (A : AuxStruct17 Φ.I) (G : ∀ a, Fin (A.r a) → R),
      ∀ a, span Ω (range (G a)) = U a ∧ ∀ j, aeval x (A.P a j) = Δ * G a j := by
  have d0 : ∀ a ∈ U 0, Δ * a ∈ span Ω (range x) ^ (e + 1) := fun a m => pow_le_pow_right' g.aux_sym_62 (Nat.le_succ e) (d a m)
  have d1 : ∀ i : Fin 2, ∀ a ∈ U i, Δ * a ∈ span Ω (range x) ^ (e + 1 + i) := Fin.forall_fin_two.2 ⟨d0, fun a m =>
    (mul_le (P := (span Ω (range x) ^ (e + 1 + 1)).comap (LinearMap.mulLeft Ω Δ))).2 (fun v p w q => by
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_left_comm, pow_succ']
      exact mul_mem_mul p (d0 w q)) (u.le m)⟩
  have i : Injective (LinearMap.mulLeft Ω Δ) := mul_right_injective₀ z
  have : ∀ a, Module.Finite Ω (span Ω (U a : Set R)) := fun a => by
    have := Module.Finite.of_fg ((fg_span (R := Ω) (finite_range x)).pow (e + 1 + a))
    rw [span_eq]
    exact .of_injective ((LinearMap.mulLeft Ω Δ).restrict (d1 a)) fun v w t => Subtype.ext (i (congrArg Subtype.val t))
  choose G m s l using fun a => exists_fun_fin_finrank_span_eq Ω (U a : Set R)
  replace s := fun a => (s a).trans (span_eq _)
  choose P p q using fun a j => aux_lem_22980.1 (d1 a _ (m a j))
  have aux_sym_861 := fun r : Fin (Φ.M + 1) × _ => add_comm 1 _ ▸ (isHomogeneous_X Ω r.1).mul (p 0 r.2)
  refine ⟨⟨e, _, P, p, fun a => .of_comp (Ideal.Quotient.liftₐ Φ.I (aeval x) g.aux_sym_10535.1).toLinearMap (by
    convert (l a).map' _ (LinearMap.ker_eq_bot.2 i) using 1
    exact _root_.funext (q a)), le_antisymm (ideal_le_of_mvpoly_aeval_lem (fun P => g.ker P _) (p 1) aux_sym_861 fun j => ?_) (ideal_le_of_mvpoly_aeval_lem (fun P => g.ker P _) aux_sym_861 (p 1) fun r => ?_),
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, subset_span o⟩, fun t => one_ne_zero (congrArg Subtype.val t)⟩⟩, G, fun a => ⟨s a, q a⟩⟩
  · have t := (u.trans ((congrArg (span Ω (range x) * ·) (s 0).symm).trans (span_mul_span _ _ _))).le (m 1 j)
    rw [q]
    refine (span_le (p := (span Ω _).comap (LinearMap.mulLeft Ω Δ))).2 ?_ t
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact subset_span ⟨(i, k), by simp only [map_mul, aeval_X, q]; exact mul_left_comm _ _ _⟩
  · rw [map_mul, aeval_X, q, mul_left_comm]
    refine (span_le (p := (span Ω _).comap (LinearMap.mulLeft Ω Δ))).2 ?_ ((s 1).ge (u.ge (mul_mem_mul (subset_span ⟨_, rfl⟩) (m 0 _))))
    rintro _ ⟨k, rfl⟩
    exact subset_span ⟨k, q 1 k⟩
theorem aux_sym_9917.aux_sym_8060 (g : aux_sym_9917 Φ ℓ x) {m : ℕ} {w : Fin m → Fin (Φ.M + 1) → L} (h : AuxNs292 Φ.I Φ.κ w) :
    ∃ (c : Fin m → adjoin Ω (range (uncurry w))) (z : Fin m → _ → _), (∀ i, c i ≠ 0 ∧ w i = (adjoin Ω (range (uncurry w))).val ∘ (c i • z i)) ∧
      aux_sym_11009 Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤ := by
  refine g.aux_sym_4826.aux_sym_294 Φ.pos (fun i => ⟨h.1 i, ?_⟩) ?_
  · have := h.2 {i}
    rwa [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = w k j} = range (w i) from Set.ext fun a => by
      simp [eq_comm]] at this
  · have := h.2 Finset.univ
    rwa [Finset.card_fin, show {a | ∃ k ∈ Finset.univ, ∃ j, a = w k j} = range (uncurry w) from Set.ext fun a => by simp [eq_comm]] at this

theorem aux_lem_22444 (fx : auxDef_13417) (mv : auxDef_899) (nu : auxDef_6409) (aux_sym_7125 : traceAlgHomDef_2) : auxDef_8442 := by
  intro fin aux_sym_4815 Ω _ _ Φ
  have : aux_sym_7723 Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := aux_exists_lem_207 Φ
  have := aux_sym_5923 g.top g.aux_decl_305
  obtain ⟨q, t, ht, aux_sym_3823⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := aux_lem_24894 (Algebra.adjoin ℚ (range Φ.b)) Φ.top (aux_lem_8402 _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = aux_sym_6666 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, aux_eq_lem_5778 Ω (aux_sym_6666 ℓ x)⟩
  have := aux_sym_5923 ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.aux_decl_305 _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl⟩ := g.sd fx nu aux_sym_7125 ht hy ty
  obtain ⟨a, n, e, aux_sym_1305, f1, em⟩ := fin _ Ω Y R S ok
  obtain ⟨Δ, -, z, del⟩ := aux_sym_1305.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.aux_le_lem_2491 (one_le.1 (one_le_pow_of_one_le' g.aux_sym_62 _))
  obtain ⟨A, G, hA⟩ := g.aux_decl_76 (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, _, q + 1, Φ.b, fun i => a + i, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), aux_sym_11009 Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.aux_sym_8060 h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, aux_sym_8248⟩ := ex
  have := aux_sym_5923 aux_sym_8248 fun c => g.aux_sym_4826.aux_decl_305 p aux_sym_8248
  choose ι hι using fun i => g.hom (p.1 i) (p.aux_sym_62 i)
  obtain ⟨-, aux_sym_4725, aux_sym_5959⟩ := alg_hom_le_lem_17 g.aux_sym_10535.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (aux_sym_5959 O (fun _ => o _) fun _ => o _).ge) fun j => aux_sym_4725 (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) aux_sym_7723.fg (by
    convert aux_decl_19 ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.aux_sym_4826.aux_sym_299 p.1 aux_sym_8248)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = aux_sym_6666 ℓ (w r.1) r.2 by
      rw [← hι, eq_of_alg_hom_lem_101, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := aux_sym_4815 _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.aux_sym_142 (a + i) n e)).2 ⟨aux_sym_1305, f1⟩ i) K m ι _
    ((aux_sym_387 Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left aux_sym_4725 _) hk) aux_sym_3823
    fun O o b => (aux_sym_5959 O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := matrix_det_ne_zero_lem_21 (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← prod_eq_of_alg_hom_lem_4, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', h_step_1969⟩ := g.aux_sym_8060 h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' h_step_1969 hy' ⊢
  obtain ⟨ψ, hψ⟩ := aux_lem_16080 aux_sym_8248 (g.aux_sym_4826.aeval_iff_of_mvpoly_lem_22 p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (h_step_1969.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, aux_sym_3336, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have aux_sym_5270 : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 aux_sym_3336) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) aux_sym_5270), fun J O U aux_sym_1303 => ?_⟩
  obtain ⟨aux_sym_7933, u', r', E', fr', aux_sym_3308, le⟩ := hj O U aux_sym_1303
  have key := move _ O (hM _ (hC J) _ u' r' E' fr' aux_sym_3308) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ aux_sym_4751 (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, aux_sym_4751, ev, aux_sym_4595 (A.hom i _), aux_sym_5461, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (aux_sym_387 Φ.F)^[ν] (ev r)).trans (aux_eq_lem_9006 _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ aux_sym_5270, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 aux_sym_7933)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end
end AuxNs5267.aux_sym_2504.N
theorem AuxNs5267.aux_sym_2504.aux_lem_22444 : AuxNs5267.aux_sym_2504.auxDef_8442 := AuxNs5267.aux_sym_2504.N.aux_lem_22444 AuxNs5267.aux_sym_2504.aux_lem_16291 AuxNs5267.aux_sym_2504.move AuxNs5267.aux_sym_2504.aux_sym_9136 AuxNs5267.aux_sym_2504.aux_sym_2746
