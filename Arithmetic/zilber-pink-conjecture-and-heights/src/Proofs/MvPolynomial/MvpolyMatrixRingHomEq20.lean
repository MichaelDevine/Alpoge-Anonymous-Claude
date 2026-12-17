import Proofs.Derivation.DerivationKaehlerPolyNeZero
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_5200
open Matrix Filter MvPowerSeries aux_sym_4504 aux_sym_4504.aux_sym_6424

theorem sum_eq_lem_287 {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ} {A : Type} [CommRing A] (G : AuxStruct77 H μ A) {h W : aux_sym_3583 n A} (e : h = G.h) {Y : aux_sym_5046 n A}
    (lo : AuxNs1402 H μ ⊤ W) (f : AuxNs6441 H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : aux_sym_5046 n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.aux_lem_11758 b y]; simp)) _
  rw [← mulVec_mulVec, G.aux_eq_lem_10024 lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem aux_sym_5827 : ringHomComplexCoeffDef := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ aux_sym_7387 (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : aux_sym_10141 (aux_sym_9608 (Fin d) (AuxStruct153 hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := aux_sym_4795 hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (aux_sym_9608 (Fin d) (AuxStruct153 hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact mem_of_complex_lem_76 (aux_lem_17543 hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := mem_of_ring_hom_complex_lem_26 hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (aux_sym_9608 (Fin d) (AuxStruct153 hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (mem_of_complex_lem_196 hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y aux_sym_6754 aux_sym_10151 aux_sym_9243 using fun i : ι => i.2.2.2.1.aux_sym_1089
  have aux_sym_3415 : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : aux_sym_5046 _ ℂ) a b := fun a b => funext fun i => congrFun₂ (aux_sym_6754 i) a b
  have hY : ∀ k ≤ J + 1, aux_sym_10389 (aux_sym_9608 (Fin d) (AuxStruct153 hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => mem_of_mvpoly_lem_80 (fun _ => mem_of_complex_lem_89 hX) (aux_sym_3415 a b ▸ aux_lem_15089 a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (aux_sym_9243 i (pderiv j)) a b]
      refine aux_sym_10389.mul (aux_sym_10141.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact sum_mem_lem_22 fun l => mul_mem (mvpoly_mem_lem_25 j (aux_mem_lem_542 e (a2 _))) (aux_mem_lem_542 (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (aux_sym_3297 s).map τ
  suffices h : ∀ k ≤ J + 1, aux_sym_10141 (aux_sym_9608 (Fin d) (AuxStruct153 hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (sum_mem_lem_22 fun b => mul_mem (hY _ e a b) (mem_of_complex_lem_76 (aux_lem_17543 hX (alg_hom_complex_lem_9 ((aux_sym_3297 s).h b)))))
      (sum_mem_lem_22 fun b => aux_mem_lem_2552 (sub_mem (hY _ e a b) (aux_lem_15089 a b)) (by
        rw [map_sub, aux_sym_3415, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => sum_eq_lem_287 G ((aux_sym_3297 s).aux_sym_5682 τ G) i.2.2.2.1.low.1 (aux_sym_10151 i) w]
    exact this

end aux_sym_6671.aux_sym_5162.aux_sym_5200
