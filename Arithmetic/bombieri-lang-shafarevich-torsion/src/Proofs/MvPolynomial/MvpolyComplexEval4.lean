import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.MvPolynomial.MvpolyComplexEval5

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_7646.E
attribute [local irreducible] aux_sym_14 aux_sym_3628 aux_sym_3715 aux_sym_2464 aux_sym_4950 AuxStruct54 aux_sym_6522 aux_sym_328

theorem aux_lem_13008 : AuxStruct91 → auxDef_13483 := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : AuxStruct41 := o.toLogStruct8.toAuxStruct41
  have y := aux_sym_7006 K hN
  obtain ⟨s, sg⟩ := o.fld_251.2 Γ J t N G hN hG
  constructor
  · have a1 := aux_sym_1878 K y (Φ := fun a x => x ∈ {x | aux_sym_3628 (G a) x}) fun Δ σ c x hx => aux_sym_208 K (aux_sym_9633 K c y) (S := fun b => {x | aux_sym_3628 (G (σ b)) x}) (pS K c s) hx
    have a2 := o.fld_889.2.2 Γ (fun _ => Fin 2) (aux_lem_605 K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | aux_sym_3628 (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | aux_sym_3628 (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | aux_sym_3628 (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := aux_sym_3149.aux_sym_3799 K (G := q) hq (aux_sym_7769 Δ (0 : Fin 2))
        have aux_sym_1323 := aux_sym_3149.aux_sym_3799 K (G := q) hq (aux_sym_7769 Δ (1 : Fin 2))
        have v := fun f hf => aux_sym_3149.aux_sym_7754 K (aux_sym_9633 K c y) (S := fun b => {x | aux_sym_3628 (G (σ b)) x}) (pS K c s) (f := f) hf
        exact aux_lem_440 K (aux_decl_375 K (v _ (aux_lem_5593 K q0 aux_sym_1323)) (aux_lem_6434 K (v _ q0) (v _ aux_sym_1323)))
    exact aux_decl_314 (aux_sym_5420 K a1 (aux_lem_440 K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : aux_sym_4937 Γ fun a => n a + 1 := aux_lem_11114 K hn (aux_sym_2745 1)
  have hc : aux_sym_4937 Γ fun a => N a - (n a + 1) := aux_lem_20048 K hN n1
  have hb : aux_sym_4937 Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := aux_lem_11114 K he (aux_lem_30096 K hm (aux_lem_30096 K hc (aux_lem_20048 K hd (aux_sym_2745 1))))
  have hE : aux_sym_4937 Γ fun a => e a + m a * (n a + 1) := aux_lem_11114 K he (aux_lem_30096 K hm n1)
  have aux_sym_6470 := aux_sym_4196 K t hc
  have aux_sym_1948 := aux_sym_4196 K y hc
  have h_step_23122 := aux_sym_10172 K y aux_sym_6470
  have aux_sym_2576 := aux_sym_7006 K n1
  have hM := aux_sym_8298.aux_sym_8905 K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => aux_sym_14 (G a) u.1 u.2)
    fun _ σ c _ hu => (aux_sym_3149.aux_sym_9366 K c (G := fun a => aux_sym_10420 (N a - (n a + 1)) (G a)) (sg _ hc) (aux_sym_3149.aux_sym_2682 K (J := fun b => J (σ b)) hu :) :)
  have a := o.fld_889.2.2 Γ _ (aux_sym_10172 K aux_sym_2576 h_step_23122) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | aux_sym_3628 (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (aux_sym_14 (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (aux_sym_14 (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | aux_sym_3628 (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine aux_sym_5420 K (aux_sym_5436 K (aux_sym_9633 K c (aux_sym_10172 K aux_sym_2576 h_step_23122)) fun Θ τ c' r hr => ?_) (aux_sym_5369.ex K (aux_sym_9633 K c y) (aux_sym_9633 K c aux_sym_2576) (aux_sym_9633 K c (aux_sym_7006 K hn)) (aux_sym_9633 K c t)
        (g := fun b => G (σ b)) (aux_sym_3149.aux_sym_1208 K c (G := G) hG) (S := fun b => {x | aux_sym_3628 (G (σ b)) x}) (pS K c s) (aux_sym_9633 K c h_step_23122) (h := q) hq)
      have k := aux_decl_406 K c c'
      have p := aux_sym_8298.aux_sym_8905 K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (aux_sym_3149.aux_sym_9366 K (aux_decl_406 K c' l) (G := q) hq (aux_sym_2935 K (aux_sym_2382 K l (aux_sym_8050 K hr).1 :) hu :) :)
      exact aux_sym_5420 K ((o.fld_889.1 Θ _ (aux_sym_9633 K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (aux_sym_3149.complex_mem_lem_81 K Θ) (aux_sym_3149.aux_sym_9366 K c' (G := q) hq hr :) (aux_sym_4826 K k hb :)).2.2.1
        (aux_sym_5369.aux_sym_8265 K (aux_sym_9633 K k y) (aux_sym_9633 K k aux_sym_6470) (aux_sym_9633 K k aux_sym_1948) (S := fun b => {x | aux_sym_3628 (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => aux_sym_14 (G (σ (τ z))) u.1 u.2) p (aux_sym_3149.aux_sym_1208 K k (G := fun a u => aux_sym_14 (G a) (Prod.fst u) (Prod.snd u)) hM :) (aux_sym_4826 K k hE :) (aux_sym_4826 K k hm :)
          (aux_sym_8050 K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → aux_sym_123 (N a) ℂ) u u' κ x, eval x (aux_sym_229 (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (aux_sym_14 (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (aux_sym_14 (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [aux_sym_229, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine aux_decl_314 a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end aux_sym_7646.C
