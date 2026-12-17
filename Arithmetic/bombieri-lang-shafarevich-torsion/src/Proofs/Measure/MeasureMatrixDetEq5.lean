import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Matrix.MatrixTraceComplexEq
import Proofs.Matrix.MatrixLinearMapComplexEq5
import Proofs.Measure.MeasureLinearMapComplexEq
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_787
variable {n r r' : ℕ}

theorem complex_eq_lem_588 (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem norm_eq_of_complex_lem_24 (x : Fin r → ℂ) : aux_sym_1914 x = ‖ev x‖ ^ 2 := by simp [aux_sym_1914, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : aux_sym_1914 x ≤ aux_sym_1914 (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    AuxNs2517.norm_eq_of_complex_inner_prod_lem (by rw [complex_eq_lem_588, complex_eq_lem_588, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [complex_eq_lem_588, ← a, h3, dotProduct_smul, ← complex_eq_lem_588, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [norm_eq_of_complex_lem_24, norm_eq_of_complex_lem_24]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n}

theorem aux_sym_209 (K : AuxNs400 G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.aux_sym_205 b [] Ω = co b (K.top Ω) := one_mulVec _
theorem aux_decl_83 (K : AuxNs400 G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.aux_sym_205 b (μ :: l) Ω = auxDef_10385 b (K.aux_sym_1211 μ) *ᵥ K.aux_sym_205 b l Ω := by
  rw [AuxNs400.aux_sym_205, AuxNs400.aux_sym_205, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem aux_sym_6061 [FiniteDimensional ℂ V] (H : AuxStruct228) (K : AuxNs400 G Z) {b : Fin r → Completion K.S} (f : K.P.AuxNs564 b) {Ω : Z.M → ℂ}
    (t : AuxNs103 (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, aux_sym_7418 (auxDef_10385 b K.P.T) (auxDef_10385 b (K.aux_sym_1211 μ)) (-2)) :
    auxDef_10385 b K.P.σ *ᵥ K.aux_sym_205 b l Ω = (-1 : ℂ) ^ l.length • K.aux_sym_205 b l Ω := by
  obtain ⟨-, -, aux_sym_9946, -, aux_sym_8362, aux_sym_4723, -⟩ := H.AuxNs3085 K.S K.P ((H.aux_sym_3143 n V G Z).2 K).1 r b f
  rw [aux_sym_4723]
  induction l with
  | nil =>
    have h1 := (aux_sym_9946 _ (AuxNs713.aux_sym_6431 K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.AuxNs5476 n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, AuxNs713.aux_eq_lem_13620] at h1
    rw [aux_sym_209]
    exact ((H.A1 _ n (auxDef_10385 b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [aux_sym_118]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (auxDef_10385 b K.P.T)).2.2.1 aux_sym_8362).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [aux_decl_83, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end aux_sym_787

open aux_sym_787 in
theorem aux_lem_12018 : AuxStruct228 → detComplexContinuousDef_3 → integralDetComplexDef_3 := by
  intro H aux_sym_7769 n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (aux_sym_7769 n Z g fun x => ⟨_, Z.aux_sym_5811 x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.aux_sym_753 n V G (Z.aux_sym_152 g h)).2.2.1 _ (Z.aux_sym_5811 x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have aux_sym_10146 : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have aux_sym_10046 : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, aux_sym_5928⟩ := aux_sym_3199.AuxNs334 H.toAuxStruct12 Z
    have v₀ := K'.aux_sym_10069.1
    have v₁ := K.aux_sym_10069.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine aux_sym_3199.aux_sym_5798 (X := (Z.aux_sym_152 g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (aux_sym_5928 z).imp fun l h => h.1) aux_sym_10146 aux_sym_10046 fun l B hB aux_sym_8287 => ?_
    refine (K'.aux_sym_10069.2.2 (c l) (hA l).1 _ aux_sym_10146 B hB aux_sym_8287).trans (Eq.trans ?_ (K.aux_sym_10069.2.2 (c l) (hA l).1 _ aux_sym_10046 B hB aux_sym_8287).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.aux_sym_4746 n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, aux_sym_1492, -⟩ := (H.aux_sym_4746 n).2.1 _ (h.1 ((c l).symm y))
    have aux_sym_838 : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← aux_sym_1492, ← p2]
    rw [← p2] at aux_sym_838
    field_simp
  · let Φ : Z.M ≃ₜ (Z.aux_sym_152 g h).M := Homeomorph.refl Z.M
    have aux_sym_6869 : ∀ c, aux_decl_16 Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have aux_sym_3724 : auxDef_11905 Φ := fun z => by
      rw [aux_sym_6869]
      exact ((H.D1 n Z).1 _ (Z.aux_sym_5811 z)).1
    obtain ⟨e, he, -⟩ := H.aux_sym_3199 n V G _ K' Z K Φ aux_sym_3724
    obtain ⟨e', aux_sym_7719, -⟩ := H.aux_sym_3199 n V G Z K _ K' Φ.symm ((H.aux_sym_918 n Z _ Φ).1 aux_sym_3724).1
    have iso := (H.aux_sym_7320 n V G _ K' Z K Φ aux_sym_3724 e e' he aux_sym_7719).1
    have p := ((H.aux_sym_3143 n V G Z).2 K).1
    have p' := ((H.aux_sym_3143 n V G _).2 K').1
    have aux_sym_1889 : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.aux_sym_5811 x)).1 s _ (mem_chart_target _ x)
      rw [aux_sym_6869] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have aux_sym_741 : ∀ X' X a, K'.aux_decl_536 X' a → K.aux_decl_536 X a → aux_decl_454 e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (aux_sym_1889 (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((aux_sym_1889 _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have aux_sym_5446 : ∀ (Z : AuxNs6851 n) (K : AuxNs400 G Z), K.aux_decl_536 K.P.N fun _ => G.N := fun Z K =>
      (H.AuxNs4719 n V G Z K).1 (fun _ => G.N) ((H.aux_sym_753 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, aux_sym_9222, aux_sym_8421, -⟩ := H.aux_sym_5200 K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, aux_sym_10146, -⟩ := H.aux_sym_5329 K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (aux_sym_741 _ _ _ (aux_sym_5446 _ K') (aux_sym_5446 Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, auxDef_9328 μ) → matrixLinearMapComplexDef_8 b' b e' *ᵥ K.aux_sym_205 b l Ω = K'.aux_sym_205 b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.AuxNs5476 n V G Z K Ω t
        have o' := H.AuxNs5476 n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (aux_sym_1889 _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [aux_sym_209, aux_sym_209 K', ← q, aux_sym_10146 _ o'.2.2.1, mulVec_mulVec, aux_sym_9222, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [aux_sym_741 _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [aux_decl_83, aux_decl_83 K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_9222, Matrix.one_mul]
    obtain ⟨-, -, -, aux_sym_3185, aux_sym_8362, aux_sym_4723, -⟩ := H.AuxNs3085 K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) aux_sym_8421 ?_ (aux_sym_6061 H K f t l fun μ m => (w μ m).2)
    rw [← aux_sym_3185 _ _ (H.aux_sym_10729 _ _ p'.1).2.2.2.1, aux_sym_4723]
    exact ((H.A1 _ _ _).2.2.1 aux_sym_8362).2.2.2.2.1

end aux_sym_7646.aux_sym_8701
