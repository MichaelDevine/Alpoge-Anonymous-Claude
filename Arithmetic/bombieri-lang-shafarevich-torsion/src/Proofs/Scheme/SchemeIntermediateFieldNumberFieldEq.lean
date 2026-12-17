import Proofs.IntermediateField.IntermediateFieldComputableList
import Proofs.Computability.ComputableList4

namespace AuxNs4304

open AuxNs255 SchemeGaloisNs NumberField IntermediateField AuxNs1944.AuxNs5077

theorem AuxNs6453.aux_lem_552 {K : AuxStruct297} {A B : AuxNs4256 K} (h : AuxNs6453 A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : AuxNs44) : listDef_93 :=
  (x.2.2.2.1, x.2.2.2.2.map (aux_sym_10853 (auxDef_1742 g (16 * x.1.1)) x.1.2))

def auxDef_11033 (g q d : ℕ) : ℕ := 9 * (q * q * (auxDef_4401 g q d).factorial)

variable [Primcodable aux_sym_4014]

private theorem aux_lem_27692 (field : computableDef_38) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ → List listDef_93, Computable R ∧ ∀ α δ n g, ∃ (ζ : aux_sym_4014) (k : ℕ) (L : List AuxNs44),
      k = auxDef_11033 g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * aux_sym_608 g k ^ 2) ∧
      R (((α, δ), n), g) = (aux_decl_403 (fun x y => open Classical in decide ((auxDef_96 g x).aux_decl_673
        (auxDef_96 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, AuxStruct19 α δ ζ n g k (q n) (auxDef_4401 g (q n) (D n (q n))) x) ∧
      ∀ m (c : AuxNs5881 g k m), c.AuxNs91 ℚ⟮α⟯ n → c.aux_decl_507 ℚ⟮α⟯ (2 * δ) → c.AuxStruct145 ℚ⟮α⟯ (3 * δ) →
        c.AuxNs3805 ζ (q n) (auxDef_4401 g (q n) (D n (q n))) → c.aux_sym_270 (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ auxDef_96 g ((k, m), y) = c := by
  classical
  have : aux_sym_9224.aux_sym_7783.ComputableClass := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := aux_lem_9206 field (aux_lem_16820 field)
  obtain ⟨Z, aux_sym_5944, z⟩ := computable_ne_zero_lem field
  have n : Computable fun x : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ => x.1.2 := aux_sym_9224.aux_sym_7783.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ => auxDef_4401 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (computable_lem_604 .snd q') d) (aux_sym_9224.aux_sym_7783.mul (.const 8) d))
      (aux_sym_9224.aux_sym_7783.mul d d)) (.const 1)
  have k : Computable fun x : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ => auxDef_11033 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    aux_sym_9224.aux_sym_7783.mul (.const 9) (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.mul q' q') (aux_sym_9224.aux_sym_7783.aux_decl_18 r))
  have ζ := aux_sym_5944.comp (aux_sym_9224.aux_sym_7783.mul (.const 2) (aux_sym_9224.aux_sym_7783.pow (computable_lem_428 .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (aux_sym_9224.aux_sym_7783.aux_lem_18339 aux_lem_29210 (g := fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ) × AuxNs44 × AuxNs44 =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((aux_sym_9224.aux_sym_7783.aux_decl_90 (aux_sym_9224.aux_sym_7783.aux_decl_90 (aux_sym_9224.aux_sym_7783.aux_decl_90 .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (aux_sym_9224.aux_sym_7783.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ) × AuxNs44 => x.2.2.2.2 := aux_sym_9224.aux_sym_7783.snd (aux_sym_9224.aux_sym_7783.snd (aux_sym_9224.aux_sym_7783.snd .snd))
  have e : Computable fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ) × AuxNs44 => equations x.1.2 x.2 := (aux_sym_9224.aux_sym_7783.aux_decl_90 x).pair
    (computable_of_list_lem_33 (computable_lem_604 (aux_sym_9224.aux_sym_7783.snd .fst) (aux_sym_9224.aux_sym_7783.aux_decl_90 (aux_sym_9224.aux_sym_7783.aux_decl_90 .snd))) (aux_sym_9224.aux_sym_7783.snd (aux_sym_9224.aux_sym_7783.aux_decl_90 .snd))
      (aux_sym_9224.aux_sym_7783.snd x))
  refine ⟨_, aux_lem_24640 (computable_of_list_lem_11 (T := fun (a : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ) x y => decide ((auxDef_96 a.2 x).aux_decl_673
    (auxDef_96 a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold aux_sym_608 auxDef_1742 auxDef_11033
  positivity

theorem computable_le_lem_8 (field : computableDef_38) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : AuxNs295 β)
    (sound : numberFieldDef_168) (complete : numberFieldFinrankDef_7 β D) (aux_sym_3124 : numberFieldFinrankDef_71 β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → numberFieldFinrankListDef_5 R b := by
  classical
  obtain ⟨R, hR, aux_sym_8131⟩ := aux_lem_27692 field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := aux_lem_8729 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), aux_sym_9224.aux_sym_7783.computable_of_list_lem
    (aux_sym_9224.aux_sym_7783.aux_lem_230 (aux_sym_9224.aux_sym_7783.add .snd (.const 1))) (h := fun (x : (aux_sym_4014 × aux_sym_4014) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((aux_sym_9224.aux_sym_7783.aux_decl_90 .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : aux_sym_4014) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : AuxNs4256 ℚ⟮α⟯, dim A = g ∧ aux_decl_507 b δ A ∧ AuxNs5676 x A) ∧
      (∀ A : AuxNs4256 ℚ⟮α⟯, dim A = g → aux_decl_507 b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), AuxNs5676 x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : AuxNs4256 ℚ⟮α⟯, AuxNs5676 x A → AuxNs5676 y B → ¬ AuxNs6453 A B := by
    obtain ⟨h₂, h₃, aux_sym_8326, aux_sym_7269⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, aux_sym_7203⟩ := aux_sym_8131 α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : aux_sym_4014) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 2 * ((x : ℚ⟮α⟯) : aux_sym_4014) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 3 * ((x : ℚ⟮α⟯) : aux_sym_4014) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : AuxNs4256 ℚ⟮α⟯} (good : aux_decl_507 b ((x : ℚ⟮α⟯) : aux_sym_4014) A) : auxDef_3244 (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((norm_iff_lem_13 x).1 good.2).1 w E
        (le_antisymm (aux_sym_3266 (E.e.comp (algebraMap ℚ⟮α⟯ aux_sym_4014)) (2 * x)) (two ▸ aux_sym_7269 _ E.e o l))⟩
    have aux_sym_645 (y) (hy : y ∈ L) : ∃ A : AuxNs4256 ℚ⟮α⟯, dim A = g ∧ aux_decl_507 b ((x : ℚ⟮α⟯) : aux_sym_4014) A ∧
        (auxDef_96 g y).AuxNs566 A ∧ AuxNs5676 (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, h_step_31642, -⟩ := p.valid.aux_lem_18434
      exact ⟨A, dim, ⟨dim.trans_le hg, (norm_iff_lem_13 x).2 ⟨(p.valid.aux_iff_lem_1946 h_step_31642 x).1 (two ▸ p.two),
        (p.valid.norm_iff_of_number_field_lem (p.exponent ▸ nine) (p.valid.aux_lem_29781 covers h₂ deg aux_sym_8326 (hg.trans (hb _ h₃)))
          h_step_31642 x).1 (three ▸ p.three)⟩⟩, h_step_31642, aux_sym_7209 p.length p.valid A h_step_31642⟩
    obtain ⟨sub, pair, cover⟩ := eq_of_list_lem_11 (fun x y => open Classical in decide ((auxDef_96 g x).aux_decl_673
      (auxDef_96 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (aux_sym_645 y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (norm_iff_lem_13 x).1 good.2
      obtain ⟨m, c, valid, small, h_step_31642, f⟩ := aux_sym_3124 _ n A k _ ζ h₂ deg aux_sym_8326 (above good)
        (by have := q₀ n; rw [hk, auxDef_11033]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := aux_sym_7203 m c valid (two ▸ (valid.aux_iff_lem_1946 h_step_31642 x).2 p) (three ▸
        (valid.norm_iff_of_number_field_lem nine (valid.aux_lem_29781 covers h₂ deg aux_sym_8326 (hg.trans (hb _ h₃))) h_step_31642 x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, aux_sym_7209 (pass _ hy).length valid A h_step_31642⟩
      · obtain ⟨B, -, -, d, p⟩ := aux_sym_645 _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.aux_lem_7345
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.aux_sym_3124 h_step_31642 d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := aux_sym_645 _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := aux_sym_645 _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg aux_sym_8326 (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.aux_sym_3124 v.aux_sym_3124 d d' (((p'.aux_lem_7345 j).aux_lem_7345 (r.aux_lem_19266 p)).aux_lem_19266 r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.aux_lem_19266 p).aux_lem_552.trans (j.aux_lem_552.trans (p'.aux_lem_19266 r').aux_lem_552)

end AuxNs4304
