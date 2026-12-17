import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq11
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs3955
theorem aux_sym_256 : auxDef_2564 fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : AuxStruct92 A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.aux_sym_1139 a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : aux_decl_563} {A : aux_sym_5167.aux_sym_6953.AuxNs6036 K} {S : Set (AuxNs243 A)} {P : AuxNs243 A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (AuxNs243 A)), auxDef_76 R O) : AuxNs48 S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem aux_sym_10411 (hk : aux_sym_7685) (aux_sym_9845 : auxDef_3369) (mod : auxDef_229) (aux_sym_4294 : auxDef_5343) (can : auxDef_11640) (aux_sym_7594 : AuxNs6879) (fin : auxDef_5734) (var : auxDef_5444) (aux_sym_4044 : finrankDef_55) :
    auxDef_13530 fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, aux_sym_9773 k (x (m • a))) →
      (∀ p q, AuxNs6466 (fun m : ℤ => x (m • a)) (p * q) → AuxNs6466 (fun m : ℤ => x (m • a)) p ∨ AuxNs6466 (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * aux_sym_7115 (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 aux_sym_7136 ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (aux_sym_9845 ι T x L eq.aux_sym_8728).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, aux_sym_7098⟩ := aux_sym_60 (fun e R h => (AuxNs1402.mvpoly_aux_5 Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (aux_sym_7594 ι T D k R β x ξ τ M) aux_sym_7136 ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.aux_sym_8728.ne a, fun a b => eq.aux_sym_8728.add a b⟩ eq.aux_sym_9241
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 aux_sym_7098
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using aux_sym_7136 1)
  obtain ⟨s⟩ := aux_sym_4294 k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (aux_sym_256 k A _ c s o _)).trans (map_zero θ))))
  have e : c.aux_decl_273 P = aux_sym_7115 (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (aux_sym_8026 hk σ (v1 _ s.emb.aux_sym_1184 _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold aux_sym_7115
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := s.emb.aux_sym_5344
    have o := Set.encard_le_encard_of_injOn (f := fun b : AuxStruct92 A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (aux_sym_4044 k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end aux_sym_3085.P.AuxNs3955

open aux_sym_3085.P.AuxNs3955 in
theorem aux_sym_3085.P.aux_sym_8032 (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (aux_sym_9845 : aux_sym_3085.auxDef_3369) (mod : aux_sym_3085.auxDef_229) (aux_sym_8060 : aux_sym_3085.auxDef_2992) (aux_sym_1184 : aux_sym_3085.auxDef_13933) (aux_sym_4294 : aux_sym_3085.auxDef_5343) (aux_sym_7358 : aux_sym_3085.auxDef_12607)
    (ind : aux_sym_3085.auxDef_3543) (aux_sym_8571 : aux_sym_3085.auxDef_13442) (can : aux_sym_3085.auxDef_11640) (rat : aux_sym_3085.auxDef_4220) (aux_sym_7594 : aux_sym_3085.AuxNs6879) (aux_sym_1283 : aux_sym_3085.auxDef_3631) (fin : aux_sym_3085.auxDef_5734) (var : aux_sym_3085.auxDef_5444) (aux_sym_4044 : aux_sym_3085.finrankDef_55)
    (tor : aux_sym_3085.auxDef_11570) (aux_sym_3744 : aux_sym_3085.finrankDef_3) (aux_sym_8963 : aux_sym_3085.auxDef_7813) : aux_sym_3085.finrankDef_44 := by
  intro cg K _ A m c
  obtain ⟨s⟩ := aux_sym_4294 K A m c
  have inj := (aux_sym_1184 K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((aux_sym_256 K A m c s z _).trans (aux_sym_256 K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := aux_sym_8060 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355
  obtain ⟨ψ, h1, -, h3, -⟩ := aux_sym_7358 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, aux_sym_9157, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := aux_sym_8571 K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, aux_sym_10954, -⟩ := aux_sym_1283 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 T x τ ρ p
  obtain ⟨aux_sym_4494, two⟩ := fin _ _ T _ Λ u H ϑ x aux_sym_10954
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_8963 A.dim).1 (Nat.pos_of_ne_zero z)
  have n := aux_decl_242 d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) aux_sym_8407 (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (aux_sym_3085.up A P)) (fun P hP => ?_) ((aux_sym_9157 h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (aux_sym_4494 _ (aux_sym_6135 _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun aux_sym_4826 => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := aux_sym_3744 cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := aux_sym_10411 hk aux_sym_9845 mod aux_sym_4294 can aux_sym_7594 fin var aux_sym_4044 _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => aux_sym_4826 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.aux_decl_273 (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.aux_decl_273 P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact aux_sym_6544 d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) aux_sym_6691 hn o w hP (q.1 P)
