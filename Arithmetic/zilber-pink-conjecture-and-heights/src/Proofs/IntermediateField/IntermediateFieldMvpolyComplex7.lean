import Proofs.Complex.ComplexLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix68

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_7689
open aux_sym_9078 MvPolynomial Finset AuxNs893 aux_sym_3620 aux_sym_3620.U.AuxNs6788
open aux_sym_2832.aux_sym_604 (aux_sym_4711)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {aux_sym_1043 : Set P → Prop} {V : Set P}

def complexCardDef_6 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 aux_sym_1043 b f, F.AuxNs400 X θ 𝒯 → F.auxDef_14139 X (F.aux_sym_4243 θ) X → aux_sym_4729.aux_sym_6058 b →
  Fintype.card κ ≤ b → AuxNs6861 θ (F.dim X (F.aux_sym_4243 θ) X) b X → Monotone f → (∀ x, aux_sym_4729.A 1 x ≤ f x) → auxDef_5787 X θ aux_sym_1043 f →
    auxDef_3351 X θ aux_sym_1043 fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem aux_lem_2544 {ω ω' : ℕ} (h : auxDef_13222 Y θ aux_sym_1043 ω V) (l : ω ≤ ω') : auxDef_13222 Y θ aux_sym_1043 ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.AuxNs6861.mono (h.2.2 W o) l⟩
theorem of_card_lem_10 (fx : aux_sym_4831) (hM : F.AuxNs400 Y θ 𝒯) (aux_sym_5862 : F.auxDef_14139 Y (F.aux_sym_4243 θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : aux_sym_6058 b) (hn : Fintype.card κ ≤ b)
    (hd : AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) Y) b Y) (f1 : Monotone f) (aux_sym_1305 : ∀ x, x ≤ f x) (aux_sym_8905 : auxDef_5787 Y θ aux_sym_1043 f) :
    auxDef_3351 Y θ aux_sym_1043 fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.card_lem_120 fx hM aux_sym_5862 (Nat.add_le_add_right hn 2) (A.AuxNs6861.mono hd (Nat.le_add_right b 2))
  have aux_sym_8407 : (b + 2) ^ A.aux_sym_2730 (Fintype.card κ) + 1 ≤ E 1 b := aux_sym_10407 hb (Le.add (Le.pow (Le.add (.aux_decl_256 le_rfl) .aux_sym_373)
    (Le.mul (Le.pow .aux_sym_373 (Le.mul (Le.add (.aux_decl_256 hn) .aux_sym_373) (Le.add (.aux_decl_256 hn) .aux_sym_373))) (Le.pow (Le.add (.aux_decl_256 hn) .aux_sym_373) .aux_sym_373))) .aux_sym_373)
  generalize (b + 2) ^ A.aux_sym_2730 (Fintype.card κ) = b₀ at hE aux_sym_8407
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have h_step_34432 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (aux_le_lem_7464 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (aux_le_lem_6896 1 x).trans (aux_sym_1305 _)
  have aux_sym_6691 := aux_le_lem_6896 1 b
  have u := aux_sym_373 hb hn h_step_34432 f2 (aux_sym_6691.trans (Nat.le_add_left _ δ))
  have aux_sym_3389 : 65536 ≤ b := hb
  have sY : ∀ W, F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun W (h : F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W) => aux_decl_194 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, AuxNs3786.aux_sym_7508 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 aux_sym_6438 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, aux_sym_6438 W h l⟩⟩
  obtain ⟨t1, t2, aux_sym_9222⟩ := AuxNs3786.aux_lem_14579 (AuxNs3786.aux_lem_3640 AuxNs3786.AuxNs1677 AuxNs3786.AuxNs3448) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W}) (by omega) (by omega) h_step_34432 f2 (Set.forall_mem_image.2 aux_sym_1323) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, aux_sym_3055, aux_sym_2416⟩ := ex
      obtain ⟨τ, hτ⟩ := aux_sym_3055.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_118 fx hM hE (aux_sym_8407.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ aux_sym_3055 hτ) aux_sym_2416.le
        (aux_sym_4257 _ aux_sym_3055)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩, ⟨σ, s1, s2⟩, aux_sym_7098⟩ := aux_sym_8905 _ V' v1 (A.AuxNs6861.mono (aux_sym_4711 v3) (aux_le_lem_6896 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k aux_sym_5555).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (aux_sym_5555.totalDegree_le.trans aux_sym_5336)) (by omega) fun W h l => (aux_sym_4257 W h Θ k aux_sym_5555).2 ?_
        have c1 : W ⊆ V' := of_complex_lem_571 v1.1 h.1.1 fun Q k a b => (aux_sym_4257 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine aux_sym_7098 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (aux_sym_8340 (aux_sym_1492 W h) (aux_sym_4257 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, aux_sym_5555⟩, -⟩ := g1 P a
        exact (v2 P k aux_sym_5555).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (aux_sym_5555.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (aux_sym_4257 W h P k aux_sym_5555).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.auxDef_14139 Y (F.aux_sym_4243 θ) W → F.auxDef_14139 Y (F.aux_sym_4243 θ) W' → AuxNs346 θ e r W → AuxNs346 θ e r W' → W = W' := fun a b c d =>
    (of_complex_lem_571 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (of_complex_lem_571 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W} := fun W h W' h' z => eq h.1 h'.1 (aux_sym_4257 W h) (z ▸ aux_sym_4257 W' h')
  have aux_sym_8753 : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (aux_le_lem_6896 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u aux_sym_8753 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_118 fx hM hE (aux_sym_8407.trans ((Nat.le_add_left _ _).trans aux_sym_8753)) e (aux_sym_1323 W h) (AuxNs3786.R.of_mvpoly_ideal_lem_37
    ((Nat.le_self_pow (by positivity) _).trans u) (aux_sym_9222 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (aux_sym_4257 W h)
  · exact absurd (a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (aux_sym_4257 W h) v2
    exact aux_sym_4711 v3

theorem aux_sym_8235 (fx : aux_sym_4831) : complexCardDef_6 := fun P κ _ Y θ 𝒯 aux_sym_1043 b f hM aux_sym_5862 hb hn hd f1 f2 aux_sym_8905 δ V c => by
  have aux_sym_1305 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have aux_sym_3389 : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (aux_le_lem_10503 (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le aux_sym_1305
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((aux_le_lem_7464 1 (f1 ((aux_le_lem_7464 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine aux_lem_2544 (of_card_lem_10 fx hM aux_sym_5862 hb hn hd f1 aux_sym_1305 aux_sym_8905 δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (aux_sym_1305 _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.aux_decl_256 (le_self_add.trans (aux_sym_1305 _))) (.aux_decl_256 ((e b le_rfl).trans (f1 le_add_self)))
  exact (aux_sym_10407 (le_trans aux_sym_3389 l) h).trans ((e _ l).trans (aux_sym_1305 _))
theorem aux_exists_lem_512 (fx : aux_sym_4831) (hM : F.AuxNs400 Y θ 𝒯) (h : F.auxDef_14139 Y (F.aux_sym_4243 θ) V) : ∃ ω, AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.aux_sym_4243 θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.AuxNs5689 (F.aux_sym_3151 θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.fld_917 κ _ (((fx.fld_710 _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.fld_1818 _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, aux_sym_41 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), of_complex_lem_49 _ _, eval_eq_zero_of_mvpoly_complex_lem_28 (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (aux_lem_7250 (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem aux_exists_lem_116 (fx : aux_sym_4831) (hM : F.AuxNs400 Y θ 𝒯) (h : {W | F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W}.Finite) : ∃ ω, auxDef_13222 Y θ aux_sym_1043 ω V := by
  choose! ω d using fun W (o : F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W) => aux_exists_lem_512 fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.AuxNs6861.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem aux_lem_12160 (fx : aux_sym_4831) (hM : F.AuxNs400 Y θ 𝒯) (z : F.auxDef_7149 Y (F.aux_sym_4243 θ) aux_sym_1043) (h : F.aux_sym_223 Y (F.aux_sym_4243 θ) V) :
    {W | F.auxDef_1201 Y (F.aux_sym_4243 θ) aux_sym_1043 V W}.Finite := by
  obtain ⟨-, aux_sym_6544, aux_sym_1186, -⟩ := fx.fld_1254 _ _ _ (fx.fld_1818 _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := aux_sym_6544 V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (aux_sym_1186 _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end AuxNs5875.aux_sym_7689
