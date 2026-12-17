import Proofs.MvPolynomial.MvpolySubfieldComplex
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
import Proofs.Matrix.MatrixDetComplexEq41

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_223 aux_sym_4243 aux_sym_4014)
open aux_sym_2832 (aux_sym_2836 aux_sym_10858 co aux_decl_215)
open aux_sym_2832.C (aux_lem_7253)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

section
variable {κ κ₂ : Type} {π₁ π₂ : κ₂ → κ} {a a' b b' : κ → ℂ} {u : κ} (aux_sym_6786 : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
include aux_sym_6786 hu
theorem aux_lem_27544 (h : aux_sym_5591 (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : aux_sym_5591 a a' := by
  obtain ⟨s, -, e⟩ := aux_lem_7253 h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := aux_sym_6786 k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact aux_lem_7253 ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem mem_of_subfield_complex_lem_11 {K : Subfield ℂ} (h : ∀ i j, a (π₁ j) * b (π₂ j) / (a (π₁ i) * b (π₂ i)) ∈ K) (i j : κ) : a j / a i ∈ K := by
  obtain ⟨i, rfl, v⟩ := aux_sym_6786 i
  obtain ⟨j, rfl, w⟩ := aux_sym_6786 j
  have := h i j
  rwa [v, w, mul_div_mul_right _ _ hu] at this
end

section
variable (a : AuxStruct182) (x : AuxStruct44) {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} (b : B.D.Base M θ 𝒯) {p z : B.P r} (m : p ∈ B.X r) (h : z ∈ aux_sym_1032 M {p})
include a 𝒟 m h in
theorem aux_decl_279 {T} (t : T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p.1) : ∃ w ∈ aux_sym_1032 M {((T, p.2) : B.P r)}, w.1 ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) z.1 ∧ B.aux_decl_311 w = B.aux_decl_311 z := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have i := aux_sym_2832.aux_sym_9218 a.l u
  have w := ((aux_sym_2832.aux_lem_4573 a.G a.l i ((a.l.fld_664 g r _ ((a.l.fld_164 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 _ m.1).2.2.1.le ⟨T, t, rfl⟩
  refine ⟨_, ⟨γ, u, δ, v, _, rfl, rfl⟩, w, ?_⟩
  obtain ⟨S, -, e⟩ := (aux_sym_2832.C.aux_lem_8873 a.l 𝒟.symm (aux_sym_2832.aux_sym_9938 a.G a.l i m.1)).le w
  refine congrArg (fun τ => aux_sym_297 B.e (B.π τ) _) (show aux_sym_2832.aux_sym_358 (aux_sym_9078.aux_sym_47 γ.1 T) = _ from ?_)
  rw [e]
  ext i j
  simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161]
include a x b m h in
theorem aux_mem_lem_715 : z ∈ B.X r ∧ aux_sym_5591 (aux_sym_2838 𝒟.θ θ p) (aux_sym_2838 𝒟.θ θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have d := aux_sym_122.aux_sym_7798 (((x.lv _ M).1 δ).1 v).1 m.2
  exact ⟨⟨aux_sym_2832.aux_sym_9938 a.G a.l (aux_sym_2832.aux_sym_9218 a.l u) m.1, d⟩, of_complex_lem_365 (𝒟.aux_lem_21341 a.G a.l u m.1) ((b.sep _ m.2 _ d).2 ⟨δ, v, rfl⟩)⟩
include a x b in
theorem continuous_lem_101 (i) : ContinuousOn (fun p => aux_sym_2838 𝒟.θ θ p i) (B.X r) :=
  ContinuousOn.mul (ContinuousOn.comp (g := fun T => 𝒟.θ T i.1) (fun _ t => (aux_sym_2832.C.matrix_complex_lem_40 a.b.hB1 t _).continuousAt.continuousWithinAt)
    continuousOn_fst fun _ t => t.1) (((x.aux_lem_9062 _).2.1 _ (b.aux_sym_5811 i.2).1).1.comp continuousOn_snd fun _ t => t.2)
end

theorem aux_lem_21623 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (l1 : finrankDef_40) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) (aux_sym_5615 : auxDef_12661) (aux_sym_8248 : aux_sym_7009) : subfieldComplexDef_15 := by
  refine fun g => aux_sym_2832.AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 g) (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 (g + g)) (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_2600 (g + g))
    (aux_sym_2832.AuxNs1460.aux_decl_400 (al (g + g)) (aux_sym_10135 (g + g)))))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_step_3401, hg₂⟩, mu, al, aux_sym_10135⟩ aux_sym_9946 r 𝔲 h_step_2034 𝒟 h_step_43268 B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 h_step_53088 K p₂ b b' le cm aux_sym_8320 h_step_39911
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ aux_sym_1032 M {p.1}, ∃ z' ∈ aux_sym_1032 M {p.2}, AuxNs21 B B' e₂ 𝔥 G z z'} = W
  have aux_sym_5687 : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ aux_sym_1032 M {p.1}, ∃ z' ∈ aux_sym_1032 M {p.2}, AuxNs21 B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have aux_sym_8799 : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((aux_sym_5687 p).1 h).1
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c 𝒮 hg
  have h_step_20042 := a.b.aux_sym_9596 _ (r + r) M c₂ h_step_3401 hg₂
  obtain ⟨π₁, π₂, hπ, aux_sym_6786⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, aux_sym_9551⟩ : ∃ (B₂ : AuxNs6218 (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), auxDef_688 e :=
    let ⟨D, e, aux_sym_9551⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.aux_sym_8210 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, aux_sym_9551⟩
  obtain ⟨-, _, aux_sym_8248⟩ := aux_sym_8248 g r B B' B₂ e E₂ e₂ aux_sym_9551 p₂
  obtain ⟨U, -, aux_sym_8248⟩ := aux_sym_8248 G
  replace aux_sym_8248 := aux_sym_8248 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (aux_sym_2836 p.1.1 p.2.1, aux_sym_297 e p.1.2 p.2.2)
  have aux_sym_2169 : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.fld_172 g r g r).1 _ _).1 (aux_sym_9551.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, aux_sym_7570 (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ AuxNs21 B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := h_step_39911 Z h.1
    obtain ⟨w, w', rfl⟩ := aux_sym_1815 e w
    have t := (aux_sym_8248 (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (aux_sym_5687 _).2 ⟨(aux_sym_2169 ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.aux_sym_10405.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (aux_sym_2832.aux_sym_324 _).symm (aux_sym_122.aux_sym_324 _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (aux_sym_2832.aux_sym_324 _).symm (aux_sym_122.aux_sym_324 _).symm⟩, t⟩, rfl, t⟩
  have aux_sym_2291 : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => aux_sym_6786 k (none, u) (.inr rfl)
  have s2 := fun u k => (aux_sym_6786 (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => aux_sym_2832.C.aux_lem_29386 aux_sym_9404 h.1.1
  have aux_sym_6544 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => aux_sym_2832.C.aux_lem_29386 aux_sym_9404 h.2.1
  have aux_sym_1186 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => aux_sym_591 (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : aux_sym_223 (B.X r ×ˢ B'.X r) (aux_sym_4243 fun p => aux_sym_5862 (aux_sym_2838 𝒟.θ θ p.1) (aux_sym_2838 h_step_43268.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact aux_sym_9434.2 ⟨aux_sym_8799, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, h_step_21333, -, t₀⟩ := (aux_sym_5687 _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((aux_sym_8248 _ _).2 t₀)
    obtain ⟨h_step_169⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, h_step_6179, b₂⟩ := x.base B₂.D M m0 aux_sym_9946
    have c0 := ((((aux_sym_10135 _ _ h_step_169 aux_sym_9946 B₂ _ Θ h_step_6179 b₂).2.1 ⊤).1 _).1 (al _ _ h_step_169 aux_sym_9946 B₂ _ Θ h_step_6179 b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : aux_sym_223 (B.X r ×ˢ B'.X r) (aux_sym_4243 fun p => aux_sym_5862 (Θ (aux_sym_5035 e p.1.2 p.2.2)) (aux_sym_5862 (co M p.1.1) (co M p.2.1))) W :=
      aux_sym_9758 c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) aux_sym_8799 fun p h => ⟨(aux_sym_2169 p).2 h, fun i => by
        rw [AuxNs6218.aux_sym_2838, aux_sym_2291 p h, mul_comm]; rfl, (aux_sym_5687 p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := of_complex_lem_702 x aux_sym_9551 aux_sym_9946 b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, aux_sym_591 (n1 p h) (aux_sym_6544 p h)⟩) c1
      have aux_sym_10146 := aux_decl_209 a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, aux_sym_591 (aux_sym_6544 p h) (aux_sym_1186 p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (aux_sym_5687 p).1 h
        obtain ⟨w, k, aux_sym_5336, aux_sym_5555⟩ := aux_decl_279 a 𝒟 m.1 u t
        obtain ⟨_, _, q, aux_sym_3657⟩ := h_step_39911 _ v.1
        obtain ⟨rfl, rfl⟩ := aux_sym_2832.LT.AuxNs4376.aux_eq_lem_14366 q
        exact ⟨((T, p.1.2), p.2), (aux_sym_5687 _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          aux_sym_3657 _ aux_sym_5336 _ (aux_sym_2832.aux_mem_lem_1481 _ (aux_mem_lem_715 a x h_step_43268 b' m.2 u').1.1), aux_sym_5555 ▸ v.2⟩, rfl, rfl⟩)
        (aux_sym_429 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [aux_sym_5862]; ring)
      have aux_sym_10046 := aux_decl_209 a.l a.b.hB1 h_step_43268 (·.2.1) (fun p h => ⟨h.2.1, aux_sym_591 (b := aux_sym_5862 _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (aux_sym_1186 p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (aux_sym_5687 p).1 h
        obtain ⟨w, k, aux_sym_5336, aux_sym_5555⟩ := aux_decl_279 a h_step_43268 m.2 u' t
        obtain ⟨_, _, q, aux_sym_3657⟩ := h_step_39911 _ v.1
        obtain ⟨rfl, rfl⟩ := aux_sym_2832.LT.AuxNs4376.aux_eq_lem_14366 q
        exact ⟨(p.1, (T, p.2.2)), (aux_sym_5687 _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          aux_sym_3657 _ (aux_sym_2832.aux_mem_lem_1481 _ (aux_mem_lem_715 a x 𝒟 b m.1 u).1.1) _ aux_sym_5336, aux_sym_5555 ▸ v.2⟩, rfl, rfl⟩)
        (aux_sym_429 aux_sym_10146 (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [aux_sym_5862]; ring)
      exact aux_sym_429 aux_sym_10046 (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [aux_sym_5862, AuxNs6218.aux_sym_2838]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(aux_mem_lem_715 a x 𝒟 b h.1 u).1, (aux_mem_lem_715 a x h_step_43268 b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := aux_lem_7253 (of_complex_lem_365 (((aux_sym_9404.mem γ).1 u).2 _ h.1.1) (((aux_sym_9404.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := h_step_20042.sep _ ((aux_sym_2169 _).2 m).1 _ ((aux_sym_2169 p).2 h).1 (by
        rw [aux_sym_2291 _ m, aux_sym_2291 p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((aux_iff_lem_81 aux_sym_9551 x.lv aux_sym_9946 _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((aux_sym_8248 _ _).2 t), Prod.ext k' ?_⟩
      change aux_sym_5035 e _ _ = aux_sym_47 _ (aux_sym_5035 e (aux_sym_47 δ _) (aux_sym_47 δ' _))
      rw [← aux_eq_lem_1239, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := aux_sym_8799 m
      have pa := aux_lem_7253 (((h_step_20042.mem β).1 k).2 _ ((aux_sym_2169 z).2 m).1)
      rw [← show (J p).1 = aux_sym_9078.aux_sym_47 β.1 (J z).1 from congrArg Prod.fst q, aux_sym_2291 p h, aux_sym_2291 z m] at pa
      obtain ⟨u, hu⟩ := (aux_sym_9404.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (aux_sym_9404.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := aux_sym_9404.sep _ h.1.1 _ m.1.1 (aux_lem_27544 (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := aux_sym_9404.sep _ h.2.1 _ m.2.1 (aux_lem_27544 (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (aux_sym_6544 p h))
      obtain ⟨α, f, α', f', d⟩ := (aux_iff_lem_81 aux_sym_9551 x.lv aux_sym_9946 _).1 (inv_mem v)
      have d2 : aux_sym_5035 e z.1.2 z.2.2 = aux_sym_5035 e (aux_sym_47 α p.1.2) (aux_sym_47 α' p.2.2) := by
        rw [← aux_eq_lem_1239, ← d, show aux_sym_5035 e p.1.2 p.2.2 = aux_sym_47 δ (J z).2 from congrArg Prod.snd q, ← aux_sym_122.aux_sym_10662, inv_mul_cancel,
          aux_sym_122.aux_sym_324]; rfl
      obtain ⟨d3, aux_sym_5663⟩ := (aux_iff_lem_1301 _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' aux_sym_5663⟩, t'⟩
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := a.G.f.fld_560 _ _ (B.X r ×ˢ B'.X r) fun p => aux_sym_5862 (aux_sym_2838 𝒟.θ θ p.1) (aux_sym_2838 h_step_43268.θ θ' p.2)
  refine (aux_sym_5336 W cl).2.1 K (aux_sym_5555 K W {p ∈ W | ∀ i j, aux_sym_5862 (aux_sym_2838 𝒟.θ θ p.1) (aux_sym_2838 h_step_43268.θ θ' p.2) i / aux_sym_5862 (aux_sym_2838 𝒟.θ θ p.1) (aux_sym_2838 h_step_43268.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨aux_sym_591 (aux_sym_591 (𝒟.model.ne _ (aux_sym_8799 h.1).1.1) (b.model.ne _ (aux_sym_8799 h.1).1.2))
      (aux_sym_591 (h_step_43268.model.ne _ (aux_sym_8799 h.1).2.1) (b'.model.ne _ (aux_sym_8799 h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (aux_sym_5687 p).1 h
  obtain ⟨m1, aux_sym_1323⟩ := aux_mem_lem_715 a x 𝒟 b m.1 u
  obtain ⟨aux_sym_1112, aux_sym_1492⟩ := aux_mem_lem_715 a x h_step_43268 b' m.2 u'
  refine (aux_sym_2832.aux_lem_28813 hf (b := (z, z')) (of_complex_lem_365 aux_sym_1323 aux_sym_1492)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (aux_sym_2832.aux_sym_6586 g r g r ∘ .inl) (aux_sym_2832.aux_sym_6586 g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (aux_sym_2832.aux_sym_6586 g r g r ∘ .inr) (aux_sym_2832.aux_sym_6586 g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, aux_sym_2836]) (aux_eq_lem_4363 _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, aux_sym_2836]) (aux_eq_lem_14707 _ _))
  obtain ⟨N, hN⟩ := aux_sym_2832.C.aux_eq_lem_16590 𝒟
  obtain ⟨N', hN'⟩ := aux_sym_2832.C.aux_eq_lem_16590 h_step_43268
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((continuous_lem_101 a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((continuous_lem_101 a x h_step_43268 b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, aux_sym_1112⟩)).mono fun _ h => aux_sym_8799 h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (aux_sym_5615 _ _ B₂ M c₂ h_step_3401 hg₂ _ _ ((aux_sym_8248 _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((aux_sym_8248 _ _).2 t)).2 Z).1 h.1)
  have j := aux_sym_8799 i
  obtain ⟨c1, c2⟩ := (AuxStruct26.aux_iff_lem_1638 aux_sym_9551).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [aux_sym_2291 w j] at q
  obtain ⟨v, aux_sym_6589⟩ := (aux_sym_9404.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (aux_sym_9404.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, mem_of_subfield_complex_lem_2 (mem_of_subfield_complex_lem_2 (fun _ _ => aux_sym_2832.C.mem_of_subfield_complex_lem_4 hN (n1 w j) (mem_of_subfield_complex_lem_11 (s1 v') hv' q) _ _) (cm _ c1))
    (mem_of_subfield_complex_lem_2 (fun _ _ => aux_sym_2832.C.mem_of_subfield_complex_lem_4 hN' (aux_sym_6544 w j) (mem_of_subfield_complex_lem_11 (s2 v) aux_sym_6589 (by simpa only [mul_comm] using q)) _ _) (aux_sym_8320 _ c2))⟩
end AuxNs1671.T
