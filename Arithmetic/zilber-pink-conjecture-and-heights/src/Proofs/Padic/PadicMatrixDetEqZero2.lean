import Proofs.Padic.PadicMatrixSubmodule

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.Ab
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4958 aux_sym_6671.AuxNs2111.M
open aux_sym_9078 (AuxNs196 aux_sym_345 aux_sym_6975)
open E (AuxStruct297)
variable {g : ℕ} {D : AuxStruct54} {C : D.AuxNs171} {y : aux_sym_3583 D.n ℝ} {U V : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g} {k k' : AuxStruct297}
  {O : ValuationSubring ℂ}

lemma aux_sym_8406 {M : Type} [AddCommGroup M] [Module ℂ M] (f : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (aux_sym_135 (aux_sym_8218 u)) (aux_sym_135 (aux_sym_8218 v)) = 0) : ∀ a ∈ aux_sym_13 U, ∀ b ∈ aux_sym_13 V, f a b = 0 := fun _ p b q =>
  aux_lem_4604 (W := LinearMap.ker (f.flip b)) (fun u m => aux_lem_4604 (W := LinearMap.ker (f (aux_sym_135 (aux_sym_8218 u)))) (h u m) q) p
lemma complex_eq_lem_413 (u v : aux_sym_3583 D.n ℚ) : ad D.L ℂ (aux_sym_135 (aux_sym_8218 u)) *ᵥ aux_sym_135 (aux_sym_8218 v) = aux_sym_135 (aux_sym_8218 (ad D.L ℚ u *ᵥ v)) := (aux_eq_lem_7300 _ _).trans (congrArg aux_sym_135 (aux_eq_lem_7051 u v))
lemma aux_lem_24311 (h : U ≤ D.aux_sym_5619 V) : ∀ a ∈ aux_sym_13 U, AuxNs4985 D.L a (aux_sym_13 V) := aux_sym_8406 (mulVecBilin ℂ ℂ ∘ₗ aux_sym_5248 D.L ℂ) fun u p v q =>
  (complex_eq_lem_413 u v).trans (by rw [aux_eq_lem_10312, aux_iff_lem_1823.1 (h p) v q]; exact funext fun i => by simp [aux_sym_135, aux_sym_8218])
lemma complex_eq_lem_52 (r : Real D U ρ y τ) : ∀ a ∈ aux_sym_13 U, ∀ b ∈ aux_sym_13 U, aux_sym_6249 ρ ℂ (ad D.L ℂ a *ᵥ b) = aux_sym_6249 ρ ℂ a * aux_sym_6249 ρ ℂ b - aux_sym_6249 ρ ℂ b * aux_sym_6249 ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (aux_sym_8406 ((mulVecBilin ℂ ℂ ∘ₗ aux_sym_5248 D.L ℂ).compr₂ (aux_sym_6249 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (aux_sym_6249 ρ ℂ) (aux_sym_6249 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (aux_sym_6249 ρ ℂ) (aux_sym_6249 ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change aux_sym_6249 ρ ℂ (ad D.L ℂ _ *ᵥ _) = aux_sym_6249 ρ ℂ _ * aux_sym_6249 ρ ℂ _ - aux_sym_6249 ρ ℂ _ * aux_sym_6249 ρ ℂ _
      rw [complex_eq_lem_413, complex_eq_lem_441, complex_eq_lem_441, complex_eq_lem_441, aux_eq_lem_6151, aux_eq_lem_6151, aux_eq_lem_6151, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma aux_sym_8706 (R : Type) [CommRing R] : aux_sym_9261 D.L R = (Int.castRingHom R).mapMatrix (aux_sym_9261 D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma aux_sym_8686 {u : aux_sym_3583 D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) : ∀ z ∈ aux_sym_13 V, aux_sym_135 (aux_sym_8218 u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (aux_lem_4604 (W := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℂ) (aux_sym_135 (aux_sym_8218 u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [aux_sym_8706 ℚ, aux_sym_8706 ℂ, mulVec, dotProduct, aux_sym_135, aux_sym_8218] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma aux_sym_8819 (x : aux_sym_3583 D.n ℂ) : ((aux_sym_9261 D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (aux_sym_9261 D.L ℤ).adjugate *ᵥ aux_sym_9261 D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, aux_sym_8706 ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma eq_of_prime_norm_lem_2 (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma aux_sym_3308 {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma det_lem_25 {N : ℕ} (h : D.AuxNs313 V N) : AuxNs882 D.L O ((aux_sym_9261 D.L ℤ).det.natAbs * N : ℕ) (aux_sym_13 V) := fun x m o i => by
  have k : ∀ j, N * (aux_sym_9261 D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := h.2 (Pi.single j 1)
    have := aux_sym_8686 aux_sym_6691 x m
    rw [show aux_sym_135 (aux_sym_8218 ((N : ℚ) • aux_sym_7755 (Pi.single j 1) - aux_sym_7755 b)) = Pi.single j (N : ℂ) - aux_sym_10120 ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [aux_sym_135, aux_sym_8218, aux_sym_7755, aux_sym_10120, e], sub_dotProduct, single_dotProduct, sub_eq_zero, aux_eq_lem_3627] at this
    exact this ▸ o _ (complex_iff_of_submodule_lem.1 le_rfl b aux_sym_8407) fun i => intCast_mem O _
  have e : N * ((aux_sym_9261 D.L ℤ).det * x i) ∈ O := by
    rw [show (aux_sym_9261 D.L ℤ).det * x i = _ from congrFun (aux_sym_8819 x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (aux_sym_9261 D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma aux_decl_343 {t : ℕ} (h : aux_sym_9078.AuxNs313 (ρ '' U) t) {x} (m : x ∈ aux_sym_13 U) (o : ∀ a ∈ aux_sym_13 U, matrixDef_318 O (aux_sym_6249 ρ ℂ a) → (aux_sym_6249 ρ ℂ x * aux_sym_6249 ρ ℂ a).trace ∈ O)
    (i j : aux_sym_6975 g) : t * aux_sym_6249 ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • aux_sym_345 (single j i 1) - aux_sym_345 B).map (Rat.castHom ℂ) * aux_sym_6249 ρ ℂ x).trace = 0 :=
    aux_lem_4604 (W := LinearMap.ker (traceLinearMap (aux_sym_6975 g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • aux_sym_345 (single j i 1) - aux_sym_345 B).map (Rat.castHom ℂ)) ∘ₗ aux_sym_6249 ρ ℂ)) (fun v s => by
      change trace (_ * aux_sym_6249 ρ ℂ _) = 0
      rw [complex_eq_lem_441, aux_eq_lem_6151]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : aux_sym_6249 ρ ℂ (aux_sym_135 (aux_sym_8218 u)) = B.map (Int.cast : ℤ → ℂ) := by rw [complex_eq_lem_441, aux_eq_lem_6151, e, aux_sym_2902.AuxNs2056.aux_eq_lem_16323]
  rw [show ((t : ℚ) • aux_sym_345 (single j i 1) - aux_sym_345 B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [aux_sym_345, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * aux_sym_6249 ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma aux_decl_367 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (t1 : auxDef_10135) {l : ℕ} [Fact l.Prime] (P : aux_sym_360 l) (i : C.AuxStruct101 k y) (le : k ≤ k')
    (d : AuxNs998 y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, aux_sym_7755 a ∈ U → ∃ A, aux_sym_345 A = (m : ℚ) • ρ (aux_sym_7755 a))
    (aux_sym_7835 : ∀ σ ∈ aux_sym_2949 k', ∃ u v, C.AuxNs1714 σ y y u ∧ aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ AuxNs449 U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ ∀ σ ∈ aux_sym_2949 k', ∃ v, aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ aux_sym_9078.AuxNs1940 N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (aux_sym_6975 g) c₀ P.O β U), d.AuxNs4273 → AuxNs882 D.L P.O ((c.factorial * β) ^ c) U)
    (aux_sym_7769 : SubmoduleStruct5 D.L c₀ (aux_sym_13 (aux_sym_5578 y)) (aux_sym_13 V) (aux_sym_13 U) (aux_sym_9323 C k y P)) {e} (tor : AuxNs104 D.L P.O t (aux_sym_13 (aux_sym_5578 y)) (aux_sym_9323 C k y P) e) (aux_sym_9054 : D.AuxNs313 V N)
    (B : ℕ) : ∃ (H : Subgroup (aux_sym_2949 k')) (k₁ : AuxStruct297), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ AuxNs200 H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → AuxNs200 H k₂ →
      b ≤ B → aux_sym_5458 U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (aux_sym_9261 D.L ℤ).det.natAbs * N ∣ β → AuxNs882 D.L P.O ((c.factorial * β) ^ c) (aux_sym_13 U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 aux_sym_1247 i le fun σ s => (aux_sym_7835 σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : aux_sym_2949 k' →* GL (Fin D.n) ℂ × GL (aux_sym_6975 g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (aux_sym_4731 P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (aux_sym_4731 P) :=
    ⟨((aux_sym_4731 P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((aux_sym_4731 P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (aux_sym_6975 g) ℂ)) (z : ℂ) => ∀ x ∈ aux_sym_13 U, matrixDef_318 P.O (aux_sym_6249 ρ ℂ x) →
    z • aux_sym_6249 ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (aux_sym_6975 g) ℂ)))
  have aux_sym_10673 : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, aux_sym_8244, aux_sym_10718⟩, aux_sym_6281⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, matrixDef_318 P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := aux_sym_10299 P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (aux_decl_188 (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => aux_sym_10718 _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' aux_sym_1771 aux_sym_1795 sp d1 d2 d3 aux_sym_5663 => lc β _ ⟨_, _, _, e, aux_sym_6249 ρ ℂ, Φ.range, aux_sym_7769, ⟨tor.1, fun χ p q => aux_sym_3308 d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => aux_sym_3308 aux_sym_5663 (det_lem_25 aux_sym_9054 x p q j)⟩, ⟨complex_lem_329 r.2.2.1, fun x p => ⟨complex_eq_lem_52 r x p, fun o p' q => aux_sym_3308 d3 ?_,
        fun o p' q => aux_sym_3308 d2 (aux_decl_343 sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ aux_sym_7635 aux_sym_4725 aux_sym_5959 => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := aux_eq_lem_5919 ((aux_lem_5135 l1 aux_sym_1247 (h σ).2 v1 v2 j).trans ((aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 v3).trans ((map_one _).trans (map_one (aux_sym_5923 j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (aux_mem_lem_1356 P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := aux_sym_5846 hm
    rw [show m * aux_sym_6249 ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, aux_sym_2902.AuxNs2056.aux_eq_lem_14167, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, aux_sym_4870⟩ := aux_sym_7835 σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => aux_mem_lem_1356 P _, fun _ _ => aux_mem_lem_1356 P _, fun x p => ⟨aux_decl_445 P aux_sym_8463 r.1 (h σ).1 p, fun q => aux_sym_10934 P aux_sym_8463 t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, aux_eq_lem_7824 P aux_sym_8463 r.1 m0 hm (h σ).1 u1 (aux_lem_5135 l1 aux_sym_1247 (h σ).2 v1 v2) aux_sym_4870 x p⟩⟩
  have w : W Γ s := aux_sym_4680 P l1 aux_sym_1247 sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, aux_sym_1771.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine aux_sym_10673 Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => aux_sym_6281 Γ' ⟨aux_sym_7635, aux_sym_4725.trans (by simp), aux_sym_5959⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 aux_sym_1795, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ aux_sym_10673 _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ aux_sym_10673 _ _ z p.2)).elim]
lemma aux_sym_7617 {N M : ℕ} (h : D.AuxNs313 U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : aux_sym_360 l), AuxNs882 D.L P.O M (aux_sym_13 U)) :
    D.AuxNs313 U M := ⟨M0, fun a => by
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := h.2 a
  have aux_sym_3759 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ aux_sym_8407
  have o : ∀ x ∈ U, (aux_sym_7755 a - (N : ℚ)⁻¹ • aux_sym_7755 b) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ aux_sym_3759 (aux_sym_7755 a), ← smul_sub, smul_dotProduct, aux_sym_6691 x p, smul_zero]
  choose z hz using fun i => eq_of_prime_norm_lem_2 (((M : ℚ) • (N : ℚ)⁻¹ • aux_sym_7755 b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := aux_sym_8686 o x p
        rw [show aux_sym_135 (aux_sym_8218 (aux_sym_7755 a - (N : ℚ)⁻¹ • aux_sym_7755 b)) = aux_sym_10120 ℂ a - aux_sym_135 (aux_sym_8218 ((N : ℚ)⁻¹ • aux_sym_7755 b)) from funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755, aux_sym_10120],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [aux_sym_135, aux_sym_8218] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • aux_sym_7755 b) i = (M * b i : ℤ) / N by simp [aux_sym_7755]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = aux_sym_7755 z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = aux_sym_7755 z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma aux_sym_165 (A : ℕ) {N : ℕ} (aux_sym_3759 : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd aux_sym_3759 ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def aux_sym_5701 (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (aux_sym_10151 : 2 ≤ Y)
lemma aux_sym_5701.mul (h : aux_sym_5701 Y x e) (h' : aux_sym_5701 Y x' e') : aux_sym_5701 Y (x * x') (e + e') := by
  rw [aux_sym_5701, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma aux_sym_5701.pow (h : aux_sym_5701 Y x e) (c : ℕ) : aux_sym_5701 Y (x ^ c) (e * c) := by rw [aux_sym_5701, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma aux_sym_5701.aux_decl_157 (h : aux_sym_5701 Y x e) (l : x' ≤ x) : aux_sym_5701 Y x' e := (Nat.cast_le.2 l).trans h
include aux_sym_10151
lemma aux_sym_5701.aux_sym_2745 (x : ℕ) : aux_sym_5701 Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two aux_sym_10151 x)
lemma aux_sym_5701.aux_sym_105 (h : aux_sym_5701 Y x e) : aux_sym_5701 Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans aux_sym_10151)
  rw [aux_sym_5701] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two aux_sym_10151 2) (zero_le_one.trans this)]
lemma aux_sym_5701.fin (x0 : 0 < x) (h : aux_sym_5701 (Y * 2 ^ x.primeFactors.card) x e) : aux_sym_5701 Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (aux_sym_165 (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (aux_sym_5701.aux_sym_2745 aux_sym_10151 _) x.cast_nonneg)
  have := h.pow 2
  rw [aux_sym_5701, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem aux_sym_10957 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (base : aux_sym_9078.auxDef_369) (a1 : aux_sym_9078.auxDef_7294) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_10256 : F.aux_sym_3740)
    (aux_sym_5655 : F.AuxNs5713) (t1 : auxDef_10135) (S : aux_sym_10109) : auxDef_8232 S := fun pl aux_sym_6786 re sp lc aux_sym_8463 aux_sym_4847 aux_sym_7835 ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, aux_sym_6786⟩ := aux_sym_6786 D
  obtain ⟨aux_sym_2847, re⟩ := re D
  obtain ⟨aux_sym_9789, aux_sym_4847⟩ := aux_sym_4847 D
  obtain ⟨aux_sym_10075, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose aux_sym_10311 aux_sym_7835 using aux_sym_7835 D
  choose cS sp using sp
  choose aux_sym_9065 lc using fun g => lc D.n D.L (aux_sym_6975 g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (aux_sym_2847 + 1), Fin (aux_sym_10311 g + 1) => ((aux_sym_9065 p.2).factorial + (aux_sym_10075 + aux_sym_10075 + (1 + aux_sym_10311 p.1 +
    (cF + 2) * aux_sym_10311 p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (aux_sym_10311 p.1).factorial + ((aux_sym_9261 D.L ℤ).det.natAbs + aux_sym_9789))) * aux_sym_9065 p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (aux_sym_10256 D U y d.2.1.1).1
  have aux_sym_9054 := Nat.find_spec ex
  have aux_sym_6281 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at aux_sym_9054 aux_sym_6281
  have aux_sym_5471 : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, aux_sym_9054, aux_sym_5701.fin aux_sym_5471 aux_sym_9054.1 ?_⟩
  obtain ⟨g₀, aux_sym_6713, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, aux_sym_7835⟩ := aux_sym_7835 g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 aux_sym_9054
  obtain ⟨N', n1, aux_sym_6544⟩ := aux_sym_4847 y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, aux_sym_9222⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_step_32677, h_step_41731, -, h_step_37955⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace aux_sym_7835 : ∀ σ ∈ aux_sym_2949 k', ∃ u v, (S.C D).AuxNs1714 σ y y u ∧ aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ AuxNs449 U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := exists_of_subfield_complex_lem (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (aux_sym_7835 σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have aux_sym_7136 : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (aux_sym_7835 σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, aux_sym_7098⟩ := aux_sym_6786 y i.1
  have lm : V ⊔ U ≤ D.aux_decl_364 y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (aux_sym_2949 k')) (k₁ : AuxStruct297), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ AuxNs200 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : aux_sym_360 l), ∀ k₂ b, k' ≤ k₂ → AuxNs200 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        aux_sym_5458 U ρ τ k₂ b → AuxNs882 D.L P.O (((aux_sym_9065 g).factorial * (t * t' * b * (aux_sym_10311 g₀).factorial * ((aux_sym_9261 D.L ℤ).det.natAbs * N') : ℕ)) ^ aux_sym_9065 g)
          (aux_sym_13 U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨aux_sym_8407, -, aux_sym_6691, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ AuxNs104 D.L P.O t₁ (aux_sym_13 (aux_sym_5578 y)) (aux_sym_9323 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_step_37955 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (aux_sym_9222 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := aux_decl_367 l1 aux_sym_1247 aux_sym_8463 t1 P i le d u.re (Nat.factorial_ne_zero _) hm aux_sym_7835
      (fun N => aux_mem_lem_705 l1 aux_sym_1247 base a1 aux_sym_3338 c2 f1 (aux_sym_7136 _ le_rfl f)) (lc g P.O) ⟨⟨(aux_sym_7098 V U d).1, (aux_sym_7098 V U d).2.1, aux_sym_8407,
        inf_le_left.trans (by rw [← d.2.2.1, aux_lem_30431])⟩, ⟨fun a m b q => aux_lem_24311 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, aux_lem_30431, aux_lem_30431, ← sup_assoc]), aux_lem_24311 d.2.2.2.1⟩, s2, aux_sym_6691⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 => h4 k₂ b _ aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', aux_sym_1771, aux_sym_1464⟩ := finrank_le_of_subgroup_lem f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace aux_sym_1464 := aux_sym_1464.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at aux_sym_1464
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := sp g k₂ τ _ (aux_sym_7136 _ le' aux_sym_1771.1) (aux_lem_27770 l1 u.re) (aux_le_lem_6702 aux_sym_10256 u ((aux_sym_5655 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace aux_sym_8407 := aux_sym_8407.trans (Nat.pow_le_pow_left (Nat.add_le_add_right aux_sym_1464 2) _)
  have aux_sym_3389 := aux_sym_6691.1.1
  have d0 := (Int.natAbs_pos (a := (aux_sym_9261 D.L ℤ).det)).2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem (by rw [aux_sym_8706 ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have aux_sym_797 := le_mul_of_one_le_right (zero_le_two.trans aux_sym_5471) o
  have aux_sym_10151 := aux_sym_5471.trans aux_sym_797
  have aux_sym_2567 : aux_sym_5701 _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans aux_sym_5471)).trans_eq (pow_one _).symm)
  have bp : ∀ a, aux_sym_5701 _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ aux_sym_2567.pow a :).aux_decl_157 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → aux_sym_5701 _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans aux_sym_5471) aux_sym_797 _)
  refine le_trans (aux_sym_5701.aux_decl_157 (((aux_sym_5701.aux_sym_2745 aux_sym_10151 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).aux_decl_157 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_step_41731)).aux_decl_157 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).aux_sym_105 aux_sym_10151).pow _)).aux_decl_157 dg).mul (bp _)).aux_sym_105 aux_sym_10151).pow _ |>.aux_decl_157 aux_sym_8407)).mul
        (aux_sym_5701.aux_sym_2745 aux_sym_10151 _) |>.mul ((aux_sym_5701.aux_sym_2745 aux_sym_10151 _).mul (up aux_sym_6544)))).pow _) (aux_sym_6281 _ (aux_sym_7617 aux_sym_9054 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans aux_sym_10151) (hE ⟨⟨g₀, Nat.lt_succ_of_le aux_sym_6713⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨aux_sym_1771.1, fun σ s => Subgroup.mem_iInf.1 (aux_sym_1771.2 σ s) _⟩ aux_sym_8407 aux_sym_6691⟩

end aux_sym_6671.aux_sym_3199.Ab
