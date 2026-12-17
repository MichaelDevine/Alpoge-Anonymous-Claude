import Proofs.Matrix.MatrixRingHomAlgHom10
import Proofs.MvPolynomial.MvpolyMatrixTrace16

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.J
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_7961
open K (aux_sym_6872)
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is)
open M (aux_sym_6799 aux_sym_5458)
theorem of_ring_hom_complex_lem_31 (lv : aux_sym_6671.F.aux_sym_3085) {T : aux_sym_6157} {D : AuxStruct54} {o : AuxNs895 T D} {C : D.AuxNs171} {m : T.aux_sym_6412} (is : Is o 1 C 3 m) {K : aux_sym_2962.AuxStruct76 D} {μ : aux_sym_601 K}
    {ψ : T.F →+* μ.M} (aux_sym_3262 : aux_decl_878 μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : auxDef_9257 (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.aux_sym_5807 3, D.Hom D (aux_sym_5088 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (aux_sym_5088 γ)).2 ⟨1, one_pos, k γ hγ, aux_sym_5088 γ⁻¹, k _ (inv_mem hγ), (L.aux_eq_lem_10532 γ).2, (L.aux_eq_lem_10532 γ).1,
    fun i j => ⟨by simp [aux_sym_5088], by simp [aux_sym_5088]⟩⟩
  exact P.aux_eq_lem_3427 aux_sym_3262 aux_lem_21571 ((is.aux_sym_5807 g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem aux_decl_770 {F : ℕ → ℕ} (H : aux_sym_10496 F) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_9531 : M.auxDef_4192 F) (en : M.complexDef_352 F) (aux_sym_877 : auxDef_3024 F) (aux_sym_10288 : complexDef_564 F) (aux_sym_6015 : auxDef_2013) (gb : listDef_85)
    (kl : auxDef_12215) : auxDef_1719 (aux_sym_8270 F) := by
  rintro T D o C m is R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 ⟨x₁, hx₁⟩ hc aux_sym_5923 v e v' e' l₁ l₂
  obtain ⟨aux_sym_9054, ms, x, g, aux_sym_10648, xs, aux_sym_7356⟩ := id aux_sym_10448
  obtain ⟨f, hf, aux_sym_7136⟩ := aux_sym_877.1 T D o C m is R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 ⟨x₁, hx₁⟩ hc aux_sym_5923 v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((aux_lem_21571 T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, h_step_43977⟩ := aux_sym_3262.co _ a₀
  obtain ⟨Q, w, b, ok, aux_sym_10975, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (subringSubgroupDef_2 T m.Γ x) aux_sym_3262 hc₀ h_step_43977 hx (fun _ => iff_of_subgroup_lem_9) s E₀ aux_sym_3597
  obtain ⟨ξ, hξ⟩ := (aux_sym_9531 T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := aux_exists_lem_494 hξ
  obtain ⟨π, pb, aux_sym_2167⟩ := aux_iff_lem_510 T g
  obtain ⟨π', pl, h_step_7060⟩ := aux_sym_3262.pull g π pb
  have h_step_48284 : a₀.AuxStruct101 ξ := one_smul T.G ξ ▸ aux_lem_16066 a₀ hξ hx 1
  obtain ⟨κ, h_step_8223, h_step_38665, hκ⟩ := aux_sym_10288 T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' aux_sym_3262
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl aux_sym_7356 h_step_48284 h_step_48284
  choose j hj using fun (u : aux_sym_7815 s.m) k => aux_sym_877.1 T D o C m is R s E₀ K μ ψ a₀ c₀ aux_sym_10448 aux_sym_3597 aux_sym_3262 ⟨x, hx⟩ hc₀ h_step_43977 (aux_sym_197 u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, h_step_39042⟩ := complex_eq_lem_689 (ms.2 a₀.I)
  have l : R ≤ F R := (AuxNs924.aux_le_lem_2368 9 R).trans (H.g.le R)
  have aux_sym_9989 : s.N ≤ R := (aux_sym_3597.2.1.1.ge.trans (rank_le_width E₀)).trans aux_sym_9054
  have aux_sym_5889 : a₀.AuxStruct101 (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans aux_sym_10648.1).symm
    rw [AuxStruct245.AuxStruct101, e, complex_iff_lem_18.1 (aux_lem_16543 a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.AuxNs199 D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.eq_of_matrix_lem_921 e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H aux_sym_3262 hc₀ pl h_step_7060 (j := of j) aux_sym_6015 (aux_lem_8788 ms.1 l) (aux_sym_9989.trans l) gp iso aux_sym_10648 (h_step_43977 x hx) hx (of_ring_hom_complex_lem_31 lv is aux_sym_3262) pb aux_sym_2167
    (fun j => (hp j).imp fun _ h => ⟨AuxNs924.aux_sym_2248 h.1 l, h.2⟩) h_step_39042 (fun j => AuxNs924.aux_sym_8505 (xs j) l)
    (complex_lem_97.2 fun i => ((en T m R ms.1 _).2 (aux_lem_17001 (aux_sym_4729.K.P.aux_sym_105 ms.1.1) i)).1 ξ)
    (complex_lem_97.2 fun i => (congrArg _ ((aux_eq_lem_3396 g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (aux_sym_7356 i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj h_step_8223 (h_step_38665 x hx aux_sym_5889) hκ
  have u := (aux_sym_6872 H.g (aux_lem_8788 ms.1 l).1).up (Nat.zero_le 28)
  have t := AuxNs5435.aux_decl_195 H.g H.r1 en H.aux_sym_3555 aux_sym_10288 kl ⟨aux_lem_8788 ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨AuxNs924.aux_sym_2248 h.1 (l.trans u), h.2⟩⟩ aux_sym_3262 gp hc₀ hc h_step_48284 (one_smul T.G ξ ▸ aux_lem_16066 a hξ hx₁ 1) ((aux_sym_9989.trans l).trans u) ok aux_sym_10975 re hw' r l₁ l₂ hf
    (aux_sym_7136.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((aux_sym_6872 H.g (aux_lem_8788 ms.1 l).1).aux_sym_326 28) ≤ aux_sym_8270 F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((aux_sym_6872 H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', AuxNs924.aux_sym_2248 p1 z, p2⟩, q⟩
end aux_sym_4729.C.J
