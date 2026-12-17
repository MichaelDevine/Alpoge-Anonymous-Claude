import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.NumberField.NumberFieldMatrixFinrankMem
import Proofs.Matrix.MatrixLinearMapComplexLe2
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module Additive NumberField
open aux_sym_5167.aux_sym_6953 (AuxNs6036)

theorem aux_sym_4044 (aux_sym_8963 : aux_sym_3085.auxDef_7813) (aux_sym_2263 : aux_sym_3085.auxDef_13533) (mod : aux_sym_3085.auxDef_229) (aux_sym_9845 : aux_sym_3085.auxDef_3369) (aux_sym_1283 : aux_sym_3085.auxDef_3631) (aux_sym_4494 : aux_sym_3085.auxDef_5734) (inv : aux_sym_3085.auxDef_10987)
    (iso : aux_sym_3085.auxDef_388) (aux_sym_729 : aux_sym_3085.ringHomDef_59) (aux_sym_8060 : aux_sym_3085.auxDef_2992) (aux_sym_4051 : aux_sym_3085.AuxNs1962) (aux_sym_1184 : aux_sym_3085.auxDef_13933) (aux_sym_7358 : aux_sym_3085.auxDef_12607) (ind : aux_sym_3085.auxDef_3543) (aux_sym_951 : aux_sym_3085.matrixComplexDef_176)
    (aux_sym_8571 : aux_sym_3085.auxDef_13442) (rat : aux_sym_3085.auxDef_4220) : aux_sym_3085.finrankDef_55 := by
  intro K _ A m c s hA t ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := aux_sym_8060 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355
  have aux_sym_5355 := aux_sym_8571 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, aux_sym_755, aux_sym_6595⟩ := aux_sym_7358 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, aux_sym_4544⟩ := (aux_sym_1184 K A m c).2.2 s.y s.emb.aux_sym_1184
  obtain ⟨L', G, eq, aux_sym_543, -⟩ := mod _ T _ s.k _ _ x _ τ aux_sym_5355
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_9845 _ T x L' eq.aux_sym_8728
  obtain ⟨Λ, u, H, ϑ, aux_sym_10954, aux_sym_3409, aux_sym_1588⟩ := aux_sym_1283 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 T x τ ρ pt
  obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := inv _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 T x τ ρ pt
  have aux_sym_7933 : s.l ≠ 0 := s.un.iso.ne
  have sp := aux_sym_4051 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := MatrixLinearMapNs3.aux_le_lem_8607 _ _ _ _ _ _ _ finrank_pos s.fd.2 (ack_pos _ _) ((aux_sym_8963 _).1 (Nat.pos_of_ne_zero hA)).1
    (ack_le_ack (Nat.le_succ 10) le_rfl) t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨aux_sym_7014, aux_sym_619⟩, aux_sym_6568, ad, aux_sym_10448⟩ := AuxNs2348.aux_eq_zero_lem_401 s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨AuxNs2348.aux_sym_60 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : aux_sym_8736 (8 * A.dim) (8 * A.dim), (AuxNs1704 s.W s.W C y ∧ ∀ l ∈ AuxStruct291 _, y l ∈ AuxStruct291 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(aux_sym_755 C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : aux_sym_8736 (8 * A.dim) (8 * A.dim)) (P : aux_sym_3085.AuxNs243 A),
    (AuxNs1704 s.W s.W C y ∧ ∀ l ∈ AuxStruct291 _, y l ∈ AuxStruct291 _) ∧ c.aux_decl_273 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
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
  have aux_sym_4183 : ∀ b ∈ S, aux_sym_9773 s.k (x b) ∧ aux_sym_7115 (ht ∘ x) b ≤ (16 * C + 1) * max t 0 := fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (aux_sym_755 C y hy.1) P
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩
  have aux_sym_7150 : ∀ b, b ∈ aux_decl_224 x (AddSubgroup.closure S) := fun b e p hp => aux_sym_5355.dense b e p (by
    rintro _ ⟨a, rfl⟩
    exact hΓ.le (aux_sym_9236 a) e p hp)
  have aux_sym_9378 : ∀ b ∈ AddSubgroup.closure S, aux_sym_9773 s.k (x b) := fun b hb => by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => exact (aux_sym_4183 b hb).1
    | zero => exact aux_sym_543
    | add a b _ _ ha hb => exact (aux_sym_8753 s.k eq.aux_sym_9241 a b ha hb).1
    | neg a _ ha => rw [← zero_sub]; exact (aux_sym_8753 s.k eq.aux_sym_9241 0 a aux_sym_543 ha).2
  have aux_sym_6786 : ∀ z, ∃ b, aux_sym_5201 s.W b = z := fun z => s.aux_sym_5355.sg.aux_lem_29120.elim fun P hP => hP ▸ P.surjective z
  have aux_sym_7587 : AuxStruct23 Λ u (AddSubgroup.closure S) := fun N hN => MatrixLinearMapNs3.aux_sym_472 aux_sym_10954.base.ker.1 N.mulVecLin.toAddMonoidHom hN fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨y', aux_sym_2778, y2⟩ := MatrixLinearMapNs3.aux_lem_4264 (W := s.W) (N := N) fun a ha => by
      obtain ⟨a', e⟩ := aux_sym_6786 (N *ᵥ aux_sym_5201 s.W a)
      exact ⟨a', (aux_sym_3409.aux_sym_5846 a').1 (by rw [e]; exact hN _ ((aux_sym_3409.aux_sym_5846 a).2 ha)), e⟩
    obtain ⟨N₀, h₀, -⟩ := hy.1
    obtain ⟨N₁, h₁⟩ := (hY y hy).1
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_5336 P hP (y' ∘ₗ y) (sp _ ⟨N * N₀, fun a => (aux_sym_2778 (y a)).trans (by rw [h₀, mulVec_mulVec])⟩
      fun l hl => y2 _ (hy.2 l hl))
    obtain ⟨z, hz⟩ := s.emb.base.aux_sym_1139 (up A P)
    obtain ⟨v, aux_sym_6589⟩ := aux_sym_6786 (N₁ *ᵥ z)
    obtain ⟨v', hv'⟩ := aux_sym_6786 (N *ᵥ aux_sym_5201 s.W v)
    refine ⟨aux_sym_5201 s.W v, _, aux_sym_1492, (aux_sym_3409.aux_sym_8744 _ _).2 ((hF _ (hY y hy)).1 N₁ h₁ z _ v hz aux_sym_6589), ?_⟩
    have := (aux_sym_3409.aux_sym_8744 _ _).2 ((hF _ aux_sym_1323).1 (N * N₁) (fun a => (aux_sym_2778 ((y ∘ₗ ψ 4) a)).trans (by rw [h₁, mulVec_mulVec])) z _ v' hz
      (by rw [hv', aux_sym_6589, mulVec_mulVec]))
    rw [hv'] at this
    exact this
  obtain ⟨r1, r2⟩ := aux_sym_2263 _ T _ s.k _ _ x _ τ aux_sym_5355 _ S ((16 * C + 1) * max t 0) s.fd.2 (mul_nonneg C0 (le_max_right _ _))
    ((aux_sym_4494 _ _ _ s.e Λ u H ϑ x aux_sym_10954).1 _ (MatrixLinearMapNs3.aux_sym_1197 5 _ le_rfl)) aux_sym_4183 aux_sym_7150 fun σ =>
      iso _ T _ s.k _ _ x _ τ aux_sym_5355 s.e _ Λ u H ϑ s.W ρ J _ σ aux_sym_10954 aux_sym_3409 aux_sym_1588 aux_sym_7167 aux_sym_4350 aux_sym_9378 aux_sym_7150 aux_sym_7587
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end aux_sym_3085.P
