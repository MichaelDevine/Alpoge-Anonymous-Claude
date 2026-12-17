import Proofs.MvPolynomial.MvpolyComplex2
set_option autoImplicit false

namespace aux_sym_7646.C
open MvPolynomial aux_sym_4033 aux_sym_7646.E

theorem aux_sym_6404.aux_sym_7754 (o : AuxStruct259) {N c : ℕ} {k J : Type} [Field k] [IsAlgClosed k] [Fintype J] {G : J → aux_sym_123 N k} (s : ringHomEvalDef_3 c G) (f : aux_sym_123 N k) :
    f ∈ aux_decl_279 (gen G) ↔ ∀ x, aux_sym_3628 G x → eval x f = 0 :=
  ⟨fun m x p => (((o.sat N k _).2.2.2.1 k (RingHom.id k) x).1.2 (((o.gen N k J G).1 k _ x).1.2 p)).2 f m,
    fun h => o.radical N c k J G s f k (RingHom.id k) fun x p => h x (((o.gen N k J G).1 k _ x).1.1 p)⟩

theorem aux_lem_32369 : AuxStruct259 → auxDef_5359 := by
  intro o N d k J _ _ _ _ G _ c s
  simp only [mvpolyEvalDef_6, ← aux_sym_6404.aux_sym_7754 o s]
  refine ⟨fun p _ => ⟨by_contra fun n => p.ne_top ((Ideal.eq_top_iff_one _).2 ((aux_sym_6404.aux_sym_7754 o s 1).2 fun x q => (n ⟨x, q⟩).elim)), fun a b _ _ => p.mem_or_mem⟩,
    fun h => ⟨fun t => (h 0).1.elim fun x q => one_ne_zero ((map_one (eval x)).symm.trans ((aux_sym_6404.aux_sym_7754 o s 1).1 (t.ge trivial) x q)),
      fun {a b} => (h _).2 a b (le_max_left _ _) (le_max_right _ _)⟩⟩
end aux_sym_7646.C
