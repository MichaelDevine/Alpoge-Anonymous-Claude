import Proofs.MvPolynomial.MvpolyMatrixDetEq66

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.S
open Matrix Complex Filter Topology MvPolynomial
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.P (E aux_sym_10006 aux_lem_6142 aux_sym_7565 aux_eq_lem_10405 aux_sym_9938 aux_sym_4150)
variable {D : AuxStruct54} (K : AuxStruct76 D) {x y : aux_sym_3583 D.n ℝ} {f : aux_sym_6710 D} {k m r : ℕ} {S : Set (aux_sym_3583 D.n ℝ)} {s : ℂ}

theorem aux_lem_27366 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (it : auxDef_4442) (aux_sym_4658 : complexDef_624) (aux_sym_4960 : auxDef_11178) (rk : mvpolyPolyComplexDef_8) : aux_sym_7729 := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := aux_sym_4960 D K k r θ bs
  obtain ⟨⟨m, G⟩, aux_sym_8244, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := aux_sym_3958 K ch aux_sym_1524 it aux_sym_4658 aux_sym_4960 bs (g1 _ aux_sym_8244)
  obtain ⟨R, hR⟩ := aux_sym_205 K aux_sym_4658 Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one aux_lem_29820 ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [aux_sym_4696] at c
  have hU : ∀ j, AuxStruct77 K.V (1, K.cd y) (aux_decl_347 K k m θ G 1) (aux_decl_347 K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have aux_sym_10648 := nhds_mem_lem_3 K aux_lem_29820 hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ AuxStruct101 (1, K.cd y) (aux_decl_347 K k m θ G 1) := fun i => AuxStruct101.aux_sym_353 (U := aux_decl_347 K k m θ G 1) (.inl i)
  have aux_sym_5344 : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => aux_eq_lem_9416 K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => aux_decl_298 hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, aux_sym_6438⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ aux_sym_10149 K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [aux_sym_5344 s x hx, aux_eq_lem_9416 K hx, aux_eq_lem_9416 K hx, pow_mul, pow_mul]
      refine ⟨?_, ((aux_sym_6438 _ x hx).2 ()).2⟩
      rw [(aux_sym_6438 _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [aux_sym_10665.aux_sym_120, aux_sym_10665.P.aux_sym_324, show aux_sym_364 D 1 = 1 from L.aux_eq_lem_9070, aux_sym_10665.P.aux_eq_lem_13875 cn hx]
      simp
    obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_196 hU mt (complex_analytic_lem_29 K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono aux_sym_10648 e) (aux_decl_326 a3 (by
      simpa only [aux_sym_5344 1 y hy, one_pow, one_mul] using (aux_sym_6438 1 y hy).1) (e _ (mem_of_mem_nhds aux_sym_10648)).1)
    exact aux_decl_298 u1 aux_sym_8753
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ aux_sym_8244)).2.2 a).2 l b).2.2 j G' h' :)
  refine AuxStruct101.congr (mul_mem (AuxStruct101.aux_sym_353 (.inr (.inr ()))) (aux_sym_5776 (fun l => AuxStruct101.aux_sym_353 (.inr (.inl (a, l)))) fun l => aux_sym_970 mt (P l))) ?_
  have aux_sym_5420 : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (matrix_det_mem_of_subalgebra_lem (𝓡 := subalgebraComplexAnalyticDef _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => complex_analytic_lem_29 K hy ((ho y hy).2 i j)).1
  filter_upwards [aux_sym_10648, aux_sym_5420.continuousAt.eventually_ne (by rwa [eq_of_complex_lem_844 K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, aux_sym_425, Sum.elim_inr, Sum.elim_inl, eq_of_complex_lem_844 K hx, aux_sym_5344 s x hx, aux_sym_4595 (p1 _), ← p2 _ x hx] at n ⊢
  simp only [aux_eq_lem_9416 K hx]
  exact aux_sym_843 n _ a b

end aux_sym_6671.aux_sym_2962.S
