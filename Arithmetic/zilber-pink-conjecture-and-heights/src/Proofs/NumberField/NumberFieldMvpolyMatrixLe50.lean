import Proofs.MvPolynomial.MvpolyMatrixTrace10
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq27
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists4
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_7646
open Matrix Complex MvPolynomial Filter Topology
open aux_sym_9078 aux_sym_2832 aux_sym_9078.aux_sym_7320.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mvpoly_det_le_lem {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem aux_sym_1070 (c1 : aux_sym_2859.AuxNs335) {M n e d η R : ℕ} {V : Set (aux_sym_3628 (g + r))} (hV : aux_sym_3620.AuxNs6792 (aux_sym_10858 g r) (aux_sym_2832.co M) Set.univ e V)
    {p : Fin n → aux_sym_3628 (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (aux_sym_3063 g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (aux_sym_2832.co M (p j)) P = 0) → ∀ T ∈ V, eval (aux_sym_2832.co M T) P = 0)
    (ar : ∀ j, ∃ (k : aux_sym_7320.AuxStruct297) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * aux_sym_2832.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * aux_sym_2832.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * aux_sym_2832.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (aux_sym_3063 g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ aux_sym_3063 g r M) ℤ)), AuxNs2430 R 𝒢 ∧ aux_sym_6599 ρ R R ∧
      V = AuxNs473 (aux_sym_10858 g r) (aux_sym_2832.co M) 𝒢 ρ := by
  choose k s aux_sym_5336 s0 aux_sym_5555 using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (aux_sym_3063 g r M) ∧ Nonempty (Fin n × aux_sym_3063 g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * aux_sym_2832.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | AuxNs2430 R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (aux_sym_2832.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := aux_lem_171 k aux_sym_5336 Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (aux_sym_5555 _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => aux_sym_2116 (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (aux_sym_5555 _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := aux_sym_2859.ring_hom_complex_eq_of_intermediate_field_lem c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((aux_sym_5555 _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, aux_sym_1112⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, aux_sym_6438⟩ := aux_sym_14 (fun j => s j • aux_sym_2832.co M (p j)) _ aux_sym_1112 (fun j => by
    rw [aux_decl_721 aux_sym_1112, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := mvpoly_det_le_lem (fun a i => E (j a, i)) β a2
  obtain ⟨P', aux_sym_2616, aux_sym_9157⟩ := aux_sym_2616 ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • aux_sym_2832.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at aux_sym_9157
  rw [Fintype.card_fin] at a1
  refine aux_sym_6438 ((aux_sym_9157 _).2.symm.trans ((aux_sym_9157 _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (aux_sym_9157 _).1.trans (h0 m m1 P' aux_sym_2616 (fun i =>
    (mul_eq_zero.1 ((aux_decl_721 aux_sym_2616 _ _).symm.trans ((aux_sym_9157 _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y aux_sym_2778 y2 => (f2 t y y2).trans (mul_le_mul (aux_sym_3620.aux_lt_lem_881 (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ aux_sym_2778 (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem aux_sym_1270 (fx : aux_sym_3620.aux_sym_4831) (f : aux_sym_7320.Frame) (G : AuxStruct184) (l : aux_sym_3875) (fb : aux_sym_10213) (h_step_11721 : aux_sym_3620.complexAnalyticEventuallyDef_11) (ms : auxDef_723) (al : schemeFinrankDef_2 6)
    (go : auxDef_9242) (cn : mvpolyComplexDistDef_10) (dg : auxDef_13382) : mvpolyComplexDef_21 := by
  intro g M lv r R aux_sym_8806 𝔥 T h sz
  have lo : ∀ k ≤ 8, AuxNs34 k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 e _)).trans lv.2⟩
  have aux_sym_6523 := lo 6 (by norm_num)
  have aux_sym_7426 := go g M aux_sym_6523
  have A := aux_sym_7426.pure.1.1.mono aux_sym_8806.1
  have aux_sym_9404 := fb.aux_sym_9596 g r M _ _ aux_sym_7426.good
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 A
  have hr := (Nat.le_add_left r g).trans aux_sym_8806.2
  have aux_sym_7579 := aux_sym_3620.aux_le_lem_6896 0 R
  have aux_sym_4128 : Fintype.card (aux_sym_3063 g r M) ≤ aux_sym_3620.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (aux_sym_6119 g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (aux_sym_3620.aux_sym_10407 hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ aux_sym_3620.E 33 R, aux_sym_3620.AuxNs6792 (aux_sym_10858 g r) (aux_sym_2832.co M) Set.univ e (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T)) := by
    obtain ⟨_, aux_sym_5355⟩ := (fb.aux_sym_4840 g r M _ _ aux_sym_7426.good).1
    obtain ⟨D, ε, d1, d2⟩ := aux_sym_220.aux_lem_26175 l.fld_1691 aux_sym_9404 aux_sym_5355
    have n1 : D.n ≤ aux_sym_3620.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le aux_sym_4128)
    have sp : D.aux_sym_1043 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := AuxNs893.A.aux_sym_1960 fx D.model ((al g M aux_sym_6523 r ⊥ D).1.sub _ sp).1 (ω := aux_sym_3620.E 32 R)
      (aux_sym_3620.aux_sym_302 (k := 31) hR (by rw [Fintype.card_fin]; have := aux_sym_3620.up (k := 31) n1; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨aux_sym_3620.aux_sym_8093 1 aux_sym_8806.1, aux_sym_3620.aux_sym_8093 1 aux_sym_8806.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, aux_sym_5336.trans (aux_sym_3620.aux_sym_302 (k := 31) hR (by
          have := (aux_sym_3620.aux_eq_lem_9873 30 1 R).le; have := aux_sym_3620.up (k := 31) aux_sym_7579; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)), aux_sym_5555⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact aux_sym_3620.aux_sym_302 (k := 32) hR (by rw [AuxNs893.A.aux_sym_2730, Fintype.card_fin]; have := le_refl (aux_sym_3620.E 32 R); have := aux_sym_3620.up (k := 32) n1; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ aux_sym_3620.E 11 R := aux_sym_3620.aux_sym_302 (k := 10) hR (by have := aux_sym_3620.up (k := 10) aux_sym_7579; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  have aux_sym_10448 : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, AuxNs4273 U N → N ≤ N' → AuxNs4273 U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, aux_sym_2832.aux_sym_7570 𝔨 T → aux_sym_1601 𝔨 R → ∃ γ 𝔩, AuxNs3229 γ ∧ auxDef_12497 c (aux_sym_47 γ.1 T) ∧ aux_sym_1601 𝔩 R ∧
      aux_sym_2832.aux_sym_7570 𝔩 (aux_sym_47 γ.1 T) ∧ aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 𝔨 T = aux_sym_2832.aux_sym_179 𝔩 (aux_sym_47 γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.fld_558 g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, aux_sym_4629⟩ := aux_exists_lem_379 G γ 𝔨
    obtain ⟨t1, -, t2⟩ := aux_lem_4573 G l i aux_sym_4629
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, aux_sym_2832.aux_sym_7570 𝔥 T₁ ∧ ∀ γ, AuxNs3229 γ → auxDef_12497 c (aux_sym_47 γ.1 T₁) → ∀ i j,
      |aux_sym_822 (aux_sym_358 (aux_sym_47 γ.1 T₁)) i j| ≤ aux_sym_3620.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, h_step_24355, -, -, u1, -, -, aux_sym_4629, -, aux_sym_8753, aux_sym_10939, -⟩ := ms 𝔩 _ R m (x.aux_sym_9307 l) s
    obtain ⟨-, d1, d2⟩ := complex_lem_94 f l ((u1.map _).smul _) aux_sym_4629 (aux_sym_8753 x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have aux_sym_5862 : ∀ (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) s, aux_sym_358 (aux_sym_283 τ v s) = τ := fun _ _ _ => by ext; simp [aux_sym_358, aux_sym_283]
    obtain ⟨τ₁, aux_sym_3055, aux_sym_2416⟩ := aux_sym_363 f c0 (hR.E 11) (aux_sym_3620.aux_sym_8093 11 hκ) (aux_sym_3620.aux_le_lem_179 11 hcR) z.1 (aux_sym_5862 τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (aux_sym_10448 aux_sym_10939 a2 hA)
    obtain ⟨T₁, aux_sym_9003, aux_sym_6212⟩ := y.ge (x.aux_lem_26489.2 (d2 τ₁ 0 0 isSymm_zero ⟨aux_sym_3055, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.aux_lem_26489.1 aux_sym_9003, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.fld_164 g r).2.1
    have aux_sym_4725 := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (aux_lem_7420 l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.fld_164 g r).2.2.1 _ aux_sym_4725
    have := (aux_lem_22877 f l.fld_558 (aux_lem_3149 l.fld_164 aux_sym_4725 e) e (aux_sym_9938 G l i aux_sym_9003.1)).2.1
    rw [← aux_sym_10662 G l i aux_sym_4725 aux_sym_9003.1, inv_mul_cancel_right, aux_sym_6212, aux_sym_5862] at this
    rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_2416
    exact fun a b => aux_sym_3620.aux_le_lem_10282 (this ▸ aux_sym_2416 γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, h_step_24355, q0, aux_sym_1323, u1, v1, v2, aux_sym_4629, -, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := ms 𝔩 _ R m (x.aux_sym_9307 l) s
  replace a2 := aux_sym_3620.up (k := 33) a2
  obtain ⟨n, q', n1, aux_sym_6544, aux_sym_1186, p, p1, p2⟩ := aux_sym_7090 f fb.hB1 h_step_11721 G l cn aux_sym_6523 ⟨aux_sym_3620.aux_sym_8093 33 aux_sym_8806.1, aux_sym_3620.aux_sym_8093 33 aux_sym_8806.2⟩
    (A.mono (aux_sym_3620.aux_le_lem_6896 33 R)) aux_sym_9404 q0 (aux_sym_1323.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) aux_sym_4629 (aux_sym_8753 x) (aux_sym_10448 aux_sym_10939 a2) (aux_sym_10448 u4 a2) (aux_sym_10448 h_step_45198 a2) x (hx γ i m)
  rw [aux_sym_3620.aux_eq_lem_9873] at n1 aux_sym_1186 p1
  choose p' aux_sym_9003 aux_sym_6212 using fun j => y.ge (x.aux_lem_26489.2 (p1 j).1)
  rw [h.aux_eq_lem_15017 h₁] at aux_sym_9003 y
  have aux_sym_5088 := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), aux_sym_6523.2.mul_right _⟩).pure
  have aux_sym_9071 : aux_sym_3620.E 95 (M * (2 * q')) ≤ aux_sym_3620.E 146 R := (aux_sym_3620.aux_le_lem_7464 95 (aux_sym_3620.aux_sym_302 (k := 50) hR (by
    have := aux_sym_3620.aux_sym_8093 50 A.le.1; have := aux_sym_3620.up (k := 50) aux_sym_1186; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))).trans_eq (aux_sym_3620.aux_eq_lem_9873 95 51 R)
  refine aux_sym_1070 aux_sym_7320.aux_sym_10276.aux_sym_9197 cut (fun j => aux_mem_lem_2483 _ (aux_sym_9003 j)) (fun k aux_sym_5336 P hP H => ?_) (fun j => AuxNs2037.aux_decl_340 f fb.hB1
    (aux_sym_5088.1.1.mono aux_sym_9071) (aux_sym_5088.2.mono aux_sym_9071) ?_) (aux_sym_3620.aux_sym_302 (k := 179) hR (by
      have := aux_sym_3620.up (k := 179) n1; have := aux_sym_3620.up (k := 179) aux_sym_4128; have := aux_sym_3620.up (k := 179) e1; have := aux_sym_3620.up (k := 179) (aux_sym_3620.aux_eq_lem_9873 9 146 R).le; have := aux_sym_3620.up (k := 179) (aux_sym_3620.aux_eq_lem_9873 17 146 R).le; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := mvpoly_complex_iff_lem_11 aux_sym_9404 i hP
    obtain ⟨t, -, ht⟩ := ((aux_sym_9404.mem δ).1 hδ).2 T' h'.1
    rw [ht, aux_decl_721 hP, (r2 T' h'.1 (aux_sym_9938 G l i h'.1)).1 (p2 k (aux_sym_5336.trans e1) P' r1 (fun j => aux_sym_6212 j ▸
      (r2 _ (aux_sym_9003 j).1 (aux_sym_9938 G l i (aux_sym_9003 j).1)).2 (H j)) _ (x.aux_lem_26489.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.aux_sym_47 f l.fld_164 l.fld_558 (aux_lem_7420 l i)
    rw [← aux_sym_6212, aux_sym_3653 G l i (aux_sym_9003 j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (aux_sym_3620.aux_le_lem_9176 (by norm_num) R))⟩,
      this.2.2⟩

end AuxNs893.aux_sym_7646
