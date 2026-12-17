import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom14
set_option autoImplicit false

namespace aux_sym_7646
open MvPolynomial aux_sym_4033
namespace AuxNs5650
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem aux_sym_4243 {z : σ → K} (h : aux_sym_9017.AuxStruct153 z D) : aux_sym_9017.AuxStruct153 (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem aux_sym_1573 {m : ℕ} {g : K} (h : aux_sym_9017.AuxStruct77 D m (fun _ => 1) g) : aux_sym_9017.AuxStruct77 (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : AuxNs5267.aux_sym_2504.J.aux_sym_7980 (D ∘ ε) (u ∘ ε) = AuxNs5267.aux_sym_2504.J.aux_sym_7980 D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → aux_sym_123 N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : AuxNs4317 G x) : aux_sym_7508 (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : aux_sym_123 N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end AuxNs5650
open AuxNs5650

theorem aux_lem_15646 : AuxStruct3 → AuxStruct32 → auxDef_8173 → auxDef_7615 → Integral → aevalDef_33 := by
  intro o _ aux_sym_7584 cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 aux_sym_3389 aux_sym_10448 can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have aux_sym_5923 : idealDef_101 e₀ (gen (aux_sym_10091 (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show aux_sym_10091 (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at aux_sym_5923
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have h_step_34112 : aux_sym_9017.AuxStruct153 (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ aux_decl_401 n) := by
    have := aux_sym_4243 (aux_decl_401 n) pt.frame
    rwa [show (x ∘ S) ∘ aux_decl_401 n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := aux_sym_10951 (E := E) (x := x) (z := g * aeval x (aux_sym_9676 γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := aux_sym_4111 pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG aux_sym_10448 pt.aux_sym_7162 n0
    have := aux_sym_7584 E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine aux_sym_208 _ fun O hO => aux_sym_196 O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ aux_decl_401 n) g hG can
      (fun _ => ⟨on hG pt.aux_sym_7162, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top h_step_34112 (aux_sym_1573 (aux_decl_401 n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (aux_sym_5923 (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k aux_sym_3389))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.aux_sym_7162.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.aux_sym_7162.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end aux_sym_7646
