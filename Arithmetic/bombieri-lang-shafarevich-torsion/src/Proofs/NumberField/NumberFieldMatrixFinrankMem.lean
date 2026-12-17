import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.LinearMap.LinearMapEqZero
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module Additive NumberField
open aux_sym_5167.aux_sym_6953 (AuxNs6036)

theorem AuxNs2348.aux_sym_60 {K : aux_decl_563} {A : AuxNs6036 K} {m : ℕ} {c : AuxNs43 A m} (s : AuxNs2662 c) {a b : aux_sym_8736 A.dim (8 * A.dim)}
    (ha : a ∈ s.Hom) (hb : b ∈ s.Hom) : a - b ∈ s.Hom := by
  obtain ⟨⟨N, h1⟩, h2⟩ := ha
  obtain ⟨⟨N', h3⟩, h4⟩ := hb
  refine ⟨⟨N - N', fun v => ?_⟩, fun v aux_sym_6589 => sub_mem (h2 v aux_sym_6589) (h4 v aux_sym_6589)⟩
  obtain ⟨P, hP⟩ := s.aux_sym_5355.sg.aux_lem_29120
  have r : ∀ p q : aux_sym_9092 (Fin (8 * A.dim)), aux_sym_152 (p - q) = aux_sym_152 p - aux_sym_152 q := fun p q => by ext <;> simp [aux_sym_152]
  rw [sub_mulVec, ← h1, ← h3, LinearMap.sub_apply, r, ← hP, map_sub]

theorem den (aux_sym_7488 : aux_sym_3085.auxDef_8356) (aux_sym_8321 : aux_sym_3085.auxDef_9684) (aux_sym_9863 : aux_sym_3085.AuxStruct134) (aux_sym_729 : aux_sym_3085.ringHomDef_59) (aux_sym_8060 : aux_sym_3085.auxDef_2992) (aux_sym_4051 : aux_sym_3085.AuxNs1962) (aux_sym_1184 : aux_sym_3085.auxDef_13933)
    (aux_sym_7358 : aux_sym_3085.auxDef_12607) (ind : aux_sym_3085.auxDef_3543) (aux_sym_951 : aux_sym_3085.matrixComplexDef_176) (aux_sym_8571 : aux_sym_3085.auxDef_13442) (rat : aux_sym_3085.auxDef_4220) : aux_sym_3085.auxDef_4243 := by
  intro K _ A m c s hA B t lw ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := aux_sym_8060 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355
  have aux_sym_5355 := aux_sym_8571 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, aux_sym_755, aux_sym_6595⟩ := aux_sym_7358 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, aux_sym_4544⟩ := (aux_sym_1184 K A m c).2.2 s.y s.emb.aux_sym_1184
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_9863 _ T _ s.k _ _ x _ τ aux_sym_5355
  have aux_sym_7933 : s.l ≠ 0 := s.un.iso.ne
  have sp := aux_sym_4051 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := AuxNs2348.aux_le_lem_6773 B _ _ _ _ _ _ _ finrank_pos s.fd.2 (aux_sym_7488.1 4 5 _ _ (Nat.le_succ 4) le_rfl)
    (le_trans (le_add_left (Nat.succ_pos 65535)) (aux_sym_7488.2.1 5 _)) (aux_sym_8321 _ (Nat.pos_of_ne_zero hA)).1 t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨aux_sym_7014, aux_sym_619⟩, aux_sym_6568, ad, aux_sym_10448⟩ := AuxNs2348.aux_eq_zero_lem_401 s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨AuxNs2348.aux_sym_60 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : aux_sym_8736 (8 * A.dim) (8 * A.dim), (AuxNs1704 s.W s.W C y ∧ ∀ l ∈ AuxStruct291 _, y l ∈ AuxStruct291 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(aux_sym_755 C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : aux_sym_8736 (8 * A.dim) (8 * A.dim)) (P : aux_sym_3085.AuxNs243 A),
    (AuxNs1704 s.W s.W C y ∧ ∀ l ∈ AuxStruct291 _, y l ∈ AuxStruct291 _) ∧ c.aux_decl_273 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨setOf _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have aux_sym_5336 : ∀ P, c.aux_decl_273 P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | AuxNs1704 s.W s.W C y' ∧ ∀ l ∈ AuxStruct291 _, y' l ∈ AuxStruct291 _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, aux_sym_619]; exact ⟨aux_sym_7014, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (aux_sym_6568 _ ha.1).2]; exact ⟨(aux_sym_6568 _ ha.1).1, neg_mem ha.2⟩
  have aux_sym_5555 : ∀ i, ∀ R ∈ aux_sym_3085.module {P | c.aux_decl_273 P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_6595 f i hf
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_5336 P hP y (sp y aux_sym_2778 y2)
    have aux_sym_9215 : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := h_step_28263
    rw [aux_sym_9215] at aux_sym_1323 aux_sym_1492
    rw [(hF _ (aux_sym_10448 _ (e1 i).1 _).1).2.2.2.2.2 f a hf aux_sym_1323 a2, ← (aux_sym_951 K A m c s f hf).2.2.1] at aux_sym_1492
    exact aux_sym_1492
  have aux_sym_9236 : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := aux_sym_10448 _ (aux_sym_10448 _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := AuxNs2348.aux_decl_448 (ψ i) n0 aux_sym_7933 (s.φ i b)
    have h2 := ((aux_sym_729 (AuxStruct92 A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (aux_sym_5355.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (aux_sym_4544 {R | n • R ∈ aux_sym_3085.module {P | c.aux_decl_273 P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact aux_sym_5555 i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  obtain ⟨r1, r2⟩ := aux_sym_8753 _ B S ((16 * C + 1) * max t 0) s.fd.2 lw (mul_nonneg C0 (le_max_right _ _)) (fun b hb => by
      obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (aux_sym_755 C y hy.1) P
      exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩)
    fun b e p hp => aux_sym_5355.dense b e p (by
      rintro _ ⟨a, rfl⟩
      exact hΓ.le (aux_sym_9236 a) e p hp)
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end aux_sym_3085.P
