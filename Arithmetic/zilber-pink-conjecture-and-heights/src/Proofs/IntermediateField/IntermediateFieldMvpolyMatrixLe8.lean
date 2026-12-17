import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEqZero4
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixFinsetCard15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.AuxNs4929
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L aux_sym_6671.aux_sym_5162.Q Filter Topology
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Lie (AuxNs120)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxStruct242} {E : aux_sym_2504 s D} {q c : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ} {Z a z : aux_sym_3583 s.s.N ℂ} {Λ : aux_sym_5566.AuxStruct24 s.l}
  {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ} {N M : ℕ} {θ : aux_sym_5046 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : AuxNs6498.DerivationMatrixDetStruct C s.s K N} {ξ : g.R →+* ℂ}
open W (aux_sym_1830)
open aux_sym_5200 (aux_lem_27985 aux_lem_21772 aux_lem_32393 aux_lem_8869)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
end
theorem aux_le_lem_10190 (c₁ c₂ c₃ : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 c₁).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 c₂).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 c₃))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => aux_le_lem_813 h (aux_sym_544 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (aux_lem_18243 h (u.trans_eq (pow_one X).symm) (aux_lem_18243 h (aux_lem_18243 h (v.trans_eq (pow_one X).symm) w) (aux_sym_544 (by positivity)
      (aux_lem_18243 h (aux_lem_18243 h (v.trans_eq (pow_one X).symm) (aux_lem_18243 h (aux_lem_18243 h (aux_sym_544 n.cast_nonneg w) (aux_sym_544 n.cast_nonneg w)) (aux_sym_544 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem aux_lem_2549 {S : aux_sym_10109} (aux_sym_8430 : aux_sym_2639.mvpolyFinrankComplexDef_2 S) (aux_sym_7439 : aux_sym_2639.auxDef_11109) (aux_sym_4002 : eventuallyNhdsDef_12) (aux_sym_1143 : mvpolyComplexCoeffDef_2) (fl : mvpolyMatrixComplexDef_30) (aux_sym_5827 : ringHomComplexCoeffDef_2) (cr : aux_sym_10278.AuxNs363 D)
    (g : AuxNs6498.DerivationMatrixDetStruct (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 s).aux_decl_400 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 c₁))))) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun (c₂ : ℕ) => ∀ ξ y (E : aux_sym_2504 s D) k η U t Λ
    (q c : aux_sym_5046 s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.aux_sym_7508 ξ y E → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → matrixDef_109 s U t y Λ (q * E) → D.AuxNs313 U B → AuxNs120 s.H.L q → AuxNs6441 s.H s.μ q →
    aux_sym_10430 D D n θ → aux_sym_79 θ y = y → E * aux_decl_38 θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : aux_sym_3583 s.s.N (MvPowerSeries (Fin (aux_decl_102 s Λ)) ℂ), AuxNs1402 s.H s.μ ⊤ W ∧ AuxNs1402 s.H s.μ ⊤ W' ∧ AuxNs1402 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      AuxNs6441 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ AuxNs6441 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 (X ^ c₂) ((W i).coeff ν) ∧ aux_sym_7169 (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, aux_sym_8430⟩ := aux_sym_8430 D cr
  obtain ⟨c₂, aux_sym_7439⟩ := aux_sym_7439 D cr
  obtain ⟨c₄, c0, nu⟩ := aux_le_lem_10190 c₁ c₂ c₃
  choose ce h_step_33965 aux_sym_1143 using fun d => (aux_sym_1143 d 3).ex
  choose aux_sym_4629 h_step_33965 aux_sym_5827 using fun d => (aux_sym_5827 D _ s K N g d 3 fd).ex
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * aux_sym_4629 d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de aux_sym_1323 aux_sym_1492 hk f e x1 aux_sym_9368 aux_sym_9616 => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on aux_sym_1323 aux_sym_1492 hk f e
  obtain ⟨aux_sym_3055, aux_sym_2416, -⟩ := aux_sym_4002 D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := aux_ne_zero_lem_481 on
  have aux_sym_5940 := ho.1
  have aux_sym_5270 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_5471 : 2 ≤ X := by linarith
  have aux_sym_8729 : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n aux_sym_5471 (add_nonneg aux_sym_5270 aux_sym_5940) x1 aux_sym_9368 aux_sym_9616
  have p := hk.1
  have aux_sym_8430 := aux_sym_8430 y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← aux_sym_2416] at aux_sym_8430
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 ((X ^ c₄) ^ (ce (aux_decl_102 s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (aux_decl_102 s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, aux_sym_918, aux_sym_3199, aux_sym_7320⟩ := aux_sym_8430 (fun i => .X (J (finSuccEquiv _ i))) hi ho (aux_lem_4423 A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (aux_eq_lem_8832 hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := aux_iff_lem_2089.1 hk; ⟨A, B, a, b⟩⟩ (aux_sym_7439 y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := aux_sym_7320 _ (aux_sym_3055 ⟨_, of_complex_lem_916 l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, aux_sym_7387 (d := aux_decl_102 s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine aux_lem_27985 (aux_sym_1143 _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (aux_sym_5471.trans aux_sym_8729) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans aux_sym_918).trans nu)
      (fun μ => ?_) (fun i => aux_lem_27985 ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact aux_sym_6671.W.aux_sym_3091.mono (aux_sym_3199 μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (aux_decl_102 s Λ) + 1)) ^ aux_sym_4629 (aux_decl_102 s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * aux_sym_4629 d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * aux_sym_4629 d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have aux_sym_5827 := fun ψ W => aux_sym_5827 (aux_decl_102 s Λ) _ ξ ψ W ((aux_sym_5471.trans aux_sym_8729).trans (le_self_pow₀ (by linarith) (ce (aux_decl_102 s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨aux_lem_27985 (aux_sym_5827 _ _ m (fun j => key (.inl j)) i ν d) b,
    aux_lem_27985 (aux_sym_5827 _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem aux_lem_2958 (ch : aux_sym_6671.N.aux_sym_8136) : auxDef_8404 := by
  intro S aux_sym_8430 aux_sym_7439 ta _ aux_sym_4002 aux_sym_7356 gt aux_sym_1143 fl aux_sym_5827 li D G _ cr
  have aux_sym_8265 := G.aux_sym_7617.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ h_step_33965 co using fun g => (aux_lem_2549 (s := G.toAuxStruct242) aux_sym_8430 aux_sym_7439 aux_sym_4002 aux_sym_1143 fl aux_sym_5827 cr g aux_sym_8265.fin.2.1 c₁).ex
  obtain ⟨c₃, aux_sym_5404⟩ := aux_sym_4729.AuxNs5718.aux_mem_lem_456 (S := (aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 G))) aux_sym_8265.fin.1 c₂ fun _ m => aux_sym_4729.AuxNs5718.aux_lem_27917 (g := G) m
  obtain ⟨c₄, li⟩ := li G.toAuxStruct242 fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := aux_sym_8265.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := aux_sym_9828 (aux_lem_900 (s := G.toAuxStruct242) on)
    have a := (aux_sym_1573 _).aux_sym_191.aux_lem_4144 l
    exact aux_sym_8240 ch (aux_lem_1256 (aux_lem_900 on) (aux_lem_28887 a).1 (aux_lem_100 f (det_lem_27 a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_lem_27 a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := aux_lem_900 (s := G.toAuxStruct242) on
  obtain ⟨q, aux_sym_1323, aux_sym_1492, Λ, A⟩ := aux_sym_7356 D _ E y p U t ge
  have aux_sym_1323 := of_subring_complex_lem_8 aux_sym_1323
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (aux_lem_313 ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := aux_sym_5344 T p (aux_lem_313 ge)
  have aux_sym_5940 := ho.1
  have aux_sym_5270 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, aux_sym_3055, -, aux_sym_7014, aux_sym_2416, aux_sym_619, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de aux_sym_1323.1 aux_sym_1492 T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, aux_sym_2778, v3, y2, f2, aux_sym_2616, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (aux_lem_15084 (aux_lem_1256 p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have aux_sym_5471 : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 aux_sym_5471 ⊢
  have b := aux_le_lem_813 aux_sym_5471 le_rfl ((aux_sym_5404 ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have aux_sym_10151 := aux_sym_5471.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : aux_sym_3583 G.s.N (MvPowerSeries (Fin d) ℂ)}, AuxNs120 G.H.L q → AuxNs6441 G.H G.μ q → AuxNs1402 G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → AuxNs6441 G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (aux_sym_1573 G.toAuxStruct242).map (MvPowerSeries.C (σ := Fin d))
    have f := aux_decl_667 f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.aux_eq_lem_8174, G'.aux_eq_lem_8174, show _ ∘ W = 0 from funext w, aux_sym_8114, mul_one] at f
    exact congrFun (aux_sym_1952 (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (aux_sym_1573 _) (aux_decl_274 a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, aux_sym_8114, one_mul])) i⟩
  have G' := (aux_sym_1573 G.toAuxStruct242).map (MvPowerSeries.C (σ := Fin (aux_decl_102 G.toAuxStruct242 ⊤)))
  obtain rfl := aux_sym_1952 G' (aux_lem_31527 (of_ring_hom_lem_48 (aux_decl_274 c1) _) (G'.aux_lem_4144 v1)) aux_sym_2778 v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ aux_sym_2616)
  obtain ⟨L, l1, aux_sym_1247⟩ := (li _ Λ q W Z aux_sym_10151 aux_sym_1323.1 aux_sym_3055 aux_sym_7014 (c0 aux_sym_1323.1 aux_sym_1492 aux_sym_7014 aux_sym_2416 f1) aux_sym_619 f1 fun i ν d => aux_lem_27985 (h1 i ν d).1 b).1
  have aux_sym_7933 := (li _ ⊤ c V Y aux_sym_10151 c1 v1 aux_sym_2778 (c0 c1 c2 aux_sym_2778 v3 f2) y2 f2 fun i ν d => aux_lem_27985 (h2 i ν d).1 b).2 rfl
    fun i ν d => aux_lem_27985 (h2 i ν d).2 b
  rw [← pow_mul] at aux_sym_7933 l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => aux_lem_27985 (l1 i j) (aux_le_lem_813 aux_sym_5471 le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [aux_sym_8241 gt A aux_sym_1323.1, hc, aux_sym_1247]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine aux_lem_27985 (sub_eq_add_neg (c i j) _ ▸ aux_lem_21772 (B' := 0) (aux_sym_7933 i j) (aux_lem_32393 (aux_lem_8869 ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ aux_lem_18243 aux_sym_5471 le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]
end aux_sym_6671.aux_sym_5162.AuxNs4929
