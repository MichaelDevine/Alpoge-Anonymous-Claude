import Proofs.MvPolynomial.MvpolySubmoduleAevalDefs
import Proofs.Derivation.DerivationMvpolySubmodule6
import Proofs.Derivation.DerivationMvpolyMatrix19

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : AuxNs400 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem ne_zero_of_subalgebra_lem {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem submodule_eq_lem_10 (D : AuxNs484 Y₀ Y g d b₀) :
    mvpolySubmoduleDef_5 Y₀ Y g d b₀ 0 = Submodule.span (Y.aux_sym_7565 0) (Set.range D.ν) := by
  rw [D.fld_2134 0]
  simp [Y.x_zero]

theorem submodule_eq_lem_12 (D : AuxNs484 Y₀ Y g d b₀) :
    submoduleDef_49 Y₀ Y g d b₀ 0 = Submodule.span (Y.aux_sym_7565 0) (Set.range D.ω) := by
  rw [D.fld_1573 0]
  simp [Y.x_zero]

theorem aux_mem_lem_2182 [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.aux_sym_7565 0)) (v : Module.Basis (Fin (n + 1)) K (derivationDef_118 k K)),
      (∀ m, ∃ t : Y.aux_sym_7565 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.aux_sym_5398 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.aux_sym_7565 0)
  obtain ⟨z, a, l, hloc⟩ := hS.aux_sym_4632 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    derivation_eq_lem_36 hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem sum_eq_of_derivation_lem_16 [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀)
    (D : AuxNs484 Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := aux_mem_lem_2182 hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [submodule_eq_lem_10 D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.aux_sym_7565 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (ne_zero_of_subalgebra_lem ht), one_smul] at h2
  have hE : ((E, 0) : derivationDef_118 k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem aux_eq_zero_lem_1614 [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀) (D : AuxNs484 Y₀ Y g d b₀)
    (w : derivationDef_118 k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := aux_mem_lem_2182 hS
  have hden : ∀ i m, ∃ s : Y.aux_sym_7565 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.aux_sym_7565 0 :=
    fun i m => hreg _ (by rw [submodule_eq_lem_10 D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ h_step_42434 using hden
  have aux_sym_5181 : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (derivationDef_118 k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.aux_sym_7565 0 := ∏ i, σ i m
  have h_step_36126 : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.aux_sym_7565 0).val _ _
  have hφ : (S : K) • v.coord m ∈ submoduleDef_49 Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.aux_sym_7565 0
    intro w' hw'
    rw [submodule_eq_lem_10 D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.aux_sym_7565 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (h_step_42434 i m)
  have h_step_15997 : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.aux_sym_7565 0) K _ (by rw [← submodule_eq_lem_12 D]; exact hφ)
  have h0 := aux_sym_5181 h_step_15997
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (ne_zero_of_subalgebra_lem h_step_36126)

theorem linear_map_ne_zero_of_derivation_lin_indep_lem [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀) (D : AuxNs484 Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, aux_sym_14 (derivationLinearMapDef_5 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : derivationDef_118 k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact aux_eq_zero_lem_1614 hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (derivationDef_53 E) := by
    have h_step_55675 :
        (fun j => ((E j, 0) : derivationDef_118 k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold derivationDef_53
    rw [linearIndependent_finCons]
    refine ⟨h_step_55675 ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : derivationDef_118 k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : derivationLinearMapDef_5 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ derivationDef_53 E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [derivationLinearMapDef_5, derivationDef_53, L]
  rw [hB]
  exact ne_zero_of_lin_indep_lem_11 _ (hrows.map' L hL)

theorem aux_eq_lem_13010 {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.aux_sym_7565 b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.aux_sym_7565 b₁ ≤ Y.aux_sym_7565 b)
    (hch : ∀ w ∈ Y.aux_sym_7565 b, w ∈ O) (h_step_25812 : ∀ w ∈ Y.aux_sym_5398 b q, w ∈ O)
    (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₁ b q z a l) (hoff : OffBoundary2 g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have h_step_33655 : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (aux_mem_lem_2352 Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) h_step_33655
  have hz : ∀ i, z i ∈ O := fun i => h_step_25812 _ (hloc.1 i).1
  have aux_sym_5293 : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := h_step_25812 _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have h_step_12352 : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 h_step_12352)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) aux_sym_5293, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem aux_mem_lem_2467 (D : AuxNs484 Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.aux_sym_7565 b, w ∈ O) {w : derivationDef_118 k K} {t : Y.aux_sym_7565 b}
    (ht : O.valuation (t : K) = 1) (h_step_50472 : (t : K) • w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ submoduleDef_49 Y₀ Y g d b₀ b := by
    rw [D.fld_1573 b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.aux_sym_7565 b :=
    (show ∀ w' ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.aux_sym_7565 b from hω)
      _ h_step_50472
  rw [map_smul, smul_eq_mul] at h1
  have aux_sym_9449 : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ aux_sym_9449 (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem linear_map_lem_2 [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀) (D : AuxNs484 Y₀ Y g d b₀) :
    derivationMvpolyLinIndepDef Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => linear_map_ne_zero_of_derivation_lin_indep_lem hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.aux_sym_7565 b, w ∈ O := fun w hw => mem_of_alg_hom_lem_15 hO hb hw
  obtain ⟨q, h_step_44009, hq⟩ := aux_eq_lem_2200 hch
  have h_step_25812 : ∀ w ∈ Y.aux_sym_5398 b q, w ∈ O := fun w hw => aux_mem_lem_2632 hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.aux_sym_4632 b q h_step_44009
  obtain ⟨F, v, -, -, aux_sym_6589, h_step_24246, hgen, -⟩ :=
    derivation_eq_lem_36 hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.aux_sym_5398 b q ∧
      u⁻¹ ∈ Y.aux_sym_5398 b q := fun m => aux_ne_zero_lem_245 (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        aux_eq_lem_13010 (hS.aux_sym_2419 b) hch h_step_25812 hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        aux_eq_lem_1645 (h_step_25812 _ (hu i).2.2.1) (h_step_25812 _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have h_step_11963 : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact aux_mem_lem_2467 D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have aux_sym_6395 : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [aux_sym_6395]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) h_step_11963,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact h_step_25812 _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [aux_sym_6589]
        rfl
      rw [matrix_det_of_derivation_lem_5 v D.ω E α, matrix_det_of_derivation_lem v h0 E]
      have aux_sym_10077 : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / aux_sym_1565 z a m := by
        ext j m
        simp [(h_step_24246 (E j) 0).2 m]
      rw [aux_sym_10077, matrix_det_eq_of_derivation_lem_6 E z (aux_sym_1565 z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [aux_sym_1565, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [aux_sym_1565, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
