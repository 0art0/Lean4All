module MC = Metalean_checker
open MC.Ast
let nat n =
  if n<0 then invalid_arg "negative natural";
  let rec go acc n = if n=0 then acc else go (MC.Datatypes.S acc) (n-1) in
  go MC.Datatypes.O n
let rec int = function MC.Datatypes.O -> 0 | MC.Datatypes.S n -> 1+int n
let bytes = [|
  MC.Byte.Rocq_x00;
  MC.Byte.Rocq_x01;
  MC.Byte.Rocq_x02;
  MC.Byte.Rocq_x03;
  MC.Byte.Rocq_x04;
  MC.Byte.Rocq_x05;
  MC.Byte.Rocq_x06;
  MC.Byte.Rocq_x07;
  MC.Byte.Rocq_x08;
  MC.Byte.Rocq_x09;
  MC.Byte.Rocq_x0a;
  MC.Byte.Rocq_x0b;
  MC.Byte.Rocq_x0c;
  MC.Byte.Rocq_x0d;
  MC.Byte.Rocq_x0e;
  MC.Byte.Rocq_x0f;
  MC.Byte.Rocq_x10;
  MC.Byte.Rocq_x11;
  MC.Byte.Rocq_x12;
  MC.Byte.Rocq_x13;
  MC.Byte.Rocq_x14;
  MC.Byte.Rocq_x15;
  MC.Byte.Rocq_x16;
  MC.Byte.Rocq_x17;
  MC.Byte.Rocq_x18;
  MC.Byte.Rocq_x19;
  MC.Byte.Rocq_x1a;
  MC.Byte.Rocq_x1b;
  MC.Byte.Rocq_x1c;
  MC.Byte.Rocq_x1d;
  MC.Byte.Rocq_x1e;
  MC.Byte.Rocq_x1f;
  MC.Byte.Rocq_x20;
  MC.Byte.Rocq_x21;
  MC.Byte.Rocq_x22;
  MC.Byte.Rocq_x23;
  MC.Byte.Rocq_x24;
  MC.Byte.Rocq_x25;
  MC.Byte.Rocq_x26;
  MC.Byte.Rocq_x27;
  MC.Byte.Rocq_x28;
  MC.Byte.Rocq_x29;
  MC.Byte.Rocq_x2a;
  MC.Byte.Rocq_x2b;
  MC.Byte.Rocq_x2c;
  MC.Byte.Rocq_x2d;
  MC.Byte.Rocq_x2e;
  MC.Byte.Rocq_x2f;
  MC.Byte.Rocq_x30;
  MC.Byte.Rocq_x31;
  MC.Byte.Rocq_x32;
  MC.Byte.Rocq_x33;
  MC.Byte.Rocq_x34;
  MC.Byte.Rocq_x35;
  MC.Byte.Rocq_x36;
  MC.Byte.Rocq_x37;
  MC.Byte.Rocq_x38;
  MC.Byte.Rocq_x39;
  MC.Byte.Rocq_x3a;
  MC.Byte.Rocq_x3b;
  MC.Byte.Rocq_x3c;
  MC.Byte.Rocq_x3d;
  MC.Byte.Rocq_x3e;
  MC.Byte.Rocq_x3f;
  MC.Byte.Rocq_x40;
  MC.Byte.Rocq_x41;
  MC.Byte.Rocq_x42;
  MC.Byte.Rocq_x43;
  MC.Byte.Rocq_x44;
  MC.Byte.Rocq_x45;
  MC.Byte.Rocq_x46;
  MC.Byte.Rocq_x47;
  MC.Byte.Rocq_x48;
  MC.Byte.Rocq_x49;
  MC.Byte.Rocq_x4a;
  MC.Byte.Rocq_x4b;
  MC.Byte.Rocq_x4c;
  MC.Byte.Rocq_x4d;
  MC.Byte.Rocq_x4e;
  MC.Byte.Rocq_x4f;
  MC.Byte.Rocq_x50;
  MC.Byte.Rocq_x51;
  MC.Byte.Rocq_x52;
  MC.Byte.Rocq_x53;
  MC.Byte.Rocq_x54;
  MC.Byte.Rocq_x55;
  MC.Byte.Rocq_x56;
  MC.Byte.Rocq_x57;
  MC.Byte.Rocq_x58;
  MC.Byte.Rocq_x59;
  MC.Byte.Rocq_x5a;
  MC.Byte.Rocq_x5b;
  MC.Byte.Rocq_x5c;
  MC.Byte.Rocq_x5d;
  MC.Byte.Rocq_x5e;
  MC.Byte.Rocq_x5f;
  MC.Byte.Rocq_x60;
  MC.Byte.Rocq_x61;
  MC.Byte.Rocq_x62;
  MC.Byte.Rocq_x63;
  MC.Byte.Rocq_x64;
  MC.Byte.Rocq_x65;
  MC.Byte.Rocq_x66;
  MC.Byte.Rocq_x67;
  MC.Byte.Rocq_x68;
  MC.Byte.Rocq_x69;
  MC.Byte.Rocq_x6a;
  MC.Byte.Rocq_x6b;
  MC.Byte.Rocq_x6c;
  MC.Byte.Rocq_x6d;
  MC.Byte.Rocq_x6e;
  MC.Byte.Rocq_x6f;
  MC.Byte.Rocq_x70;
  MC.Byte.Rocq_x71;
  MC.Byte.Rocq_x72;
  MC.Byte.Rocq_x73;
  MC.Byte.Rocq_x74;
  MC.Byte.Rocq_x75;
  MC.Byte.Rocq_x76;
  MC.Byte.Rocq_x77;
  MC.Byte.Rocq_x78;
  MC.Byte.Rocq_x79;
  MC.Byte.Rocq_x7a;
  MC.Byte.Rocq_x7b;
  MC.Byte.Rocq_x7c;
  MC.Byte.Rocq_x7d;
  MC.Byte.Rocq_x7e;
  MC.Byte.Rocq_x7f;
  MC.Byte.Rocq_x80;
  MC.Byte.Rocq_x81;
  MC.Byte.Rocq_x82;
  MC.Byte.Rocq_x83;
  MC.Byte.Rocq_x84;
  MC.Byte.Rocq_x85;
  MC.Byte.Rocq_x86;
  MC.Byte.Rocq_x87;
  MC.Byte.Rocq_x88;
  MC.Byte.Rocq_x89;
  MC.Byte.Rocq_x8a;
  MC.Byte.Rocq_x8b;
  MC.Byte.Rocq_x8c;
  MC.Byte.Rocq_x8d;
  MC.Byte.Rocq_x8e;
  MC.Byte.Rocq_x8f;
  MC.Byte.Rocq_x90;
  MC.Byte.Rocq_x91;
  MC.Byte.Rocq_x92;
  MC.Byte.Rocq_x93;
  MC.Byte.Rocq_x94;
  MC.Byte.Rocq_x95;
  MC.Byte.Rocq_x96;
  MC.Byte.Rocq_x97;
  MC.Byte.Rocq_x98;
  MC.Byte.Rocq_x99;
  MC.Byte.Rocq_x9a;
  MC.Byte.Rocq_x9b;
  MC.Byte.Rocq_x9c;
  MC.Byte.Rocq_x9d;
  MC.Byte.Rocq_x9e;
  MC.Byte.Rocq_x9f;
  MC.Byte.Rocq_xa0;
  MC.Byte.Rocq_xa1;
  MC.Byte.Rocq_xa2;
  MC.Byte.Rocq_xa3;
  MC.Byte.Rocq_xa4;
  MC.Byte.Rocq_xa5;
  MC.Byte.Rocq_xa6;
  MC.Byte.Rocq_xa7;
  MC.Byte.Rocq_xa8;
  MC.Byte.Rocq_xa9;
  MC.Byte.Rocq_xaa;
  MC.Byte.Rocq_xab;
  MC.Byte.Rocq_xac;
  MC.Byte.Rocq_xad;
  MC.Byte.Rocq_xae;
  MC.Byte.Rocq_xaf;
  MC.Byte.Rocq_xb0;
  MC.Byte.Rocq_xb1;
  MC.Byte.Rocq_xb2;
  MC.Byte.Rocq_xb3;
  MC.Byte.Rocq_xb4;
  MC.Byte.Rocq_xb5;
  MC.Byte.Rocq_xb6;
  MC.Byte.Rocq_xb7;
  MC.Byte.Rocq_xb8;
  MC.Byte.Rocq_xb9;
  MC.Byte.Rocq_xba;
  MC.Byte.Rocq_xbb;
  MC.Byte.Rocq_xbc;
  MC.Byte.Rocq_xbd;
  MC.Byte.Rocq_xbe;
  MC.Byte.Rocq_xbf;
  MC.Byte.Rocq_xc0;
  MC.Byte.Rocq_xc1;
  MC.Byte.Rocq_xc2;
  MC.Byte.Rocq_xc3;
  MC.Byte.Rocq_xc4;
  MC.Byte.Rocq_xc5;
  MC.Byte.Rocq_xc6;
  MC.Byte.Rocq_xc7;
  MC.Byte.Rocq_xc8;
  MC.Byte.Rocq_xc9;
  MC.Byte.Rocq_xca;
  MC.Byte.Rocq_xcb;
  MC.Byte.Rocq_xcc;
  MC.Byte.Rocq_xcd;
  MC.Byte.Rocq_xce;
  MC.Byte.Rocq_xcf;
  MC.Byte.Rocq_xd0;
  MC.Byte.Rocq_xd1;
  MC.Byte.Rocq_xd2;
  MC.Byte.Rocq_xd3;
  MC.Byte.Rocq_xd4;
  MC.Byte.Rocq_xd5;
  MC.Byte.Rocq_xd6;
  MC.Byte.Rocq_xd7;
  MC.Byte.Rocq_xd8;
  MC.Byte.Rocq_xd9;
  MC.Byte.Rocq_xda;
  MC.Byte.Rocq_xdb;
  MC.Byte.Rocq_xdc;
  MC.Byte.Rocq_xdd;
  MC.Byte.Rocq_xde;
  MC.Byte.Rocq_xdf;
  MC.Byte.Rocq_xe0;
  MC.Byte.Rocq_xe1;
  MC.Byte.Rocq_xe2;
  MC.Byte.Rocq_xe3;
  MC.Byte.Rocq_xe4;
  MC.Byte.Rocq_xe5;
  MC.Byte.Rocq_xe6;
  MC.Byte.Rocq_xe7;
  MC.Byte.Rocq_xe8;
  MC.Byte.Rocq_xe9;
  MC.Byte.Rocq_xea;
  MC.Byte.Rocq_xeb;
  MC.Byte.Rocq_xec;
  MC.Byte.Rocq_xed;
  MC.Byte.Rocq_xee;
  MC.Byte.Rocq_xef;
  MC.Byte.Rocq_xf0;
  MC.Byte.Rocq_xf1;
  MC.Byte.Rocq_xf2;
  MC.Byte.Rocq_xf3;
  MC.Byte.Rocq_xf4;
  MC.Byte.Rocq_xf5;
  MC.Byte.Rocq_xf6;
  MC.Byte.Rocq_xf7;
  MC.Byte.Rocq_xf8;
  MC.Byte.Rocq_xf9;
  MC.Byte.Rocq_xfa;
  MC.Byte.Rocq_xfb;
  MC.Byte.Rocq_xfc;
  MC.Byte.Rocq_xfd;
  MC.Byte.Rocq_xfe;
  MC.Byte.Rocq_xff
|]
let string s =
  let r=ref MC.Bytestring.String.EmptyString in
  for i=String.length s-1 downto 0 do
    r:=MC.Bytestring.String.String(bytes.(Char.code s.[i]),!r)
  done; !r
let unstring s =
  let b=Buffer.create 32 in
  let rec go = function MC.Bytestring.String.EmptyString -> Buffer.contents b
    | MC.Bytestring.String.String(c,s) ->
      let rec index i = if bytes.(i)=c then i else index(i+1) in
      Buffer.add_char b (Char.chr(index 0)); go s in go s
let kn name mask = MC.Kernames.MPfile [string "LeanDirect"],
  string (Yojson.Safe.to_string (Lean_export.name_json name) ^ "@" ^ string_of_int mask)
let ind kn = {MC.Kernames.inductive_mind=kn;inductive_ind=nat 0}
let binder n = {MC.BasicAst.binder_name=(if n=[] then MC.BasicAst.Rocq_nAnon
  else MC.BasicAst.Rocq_nNamed(string(Lean_export.show n)));
  binder_relevance=MC.BasicAst.Relevant}
let rel n = Rocq_tRel(nat n)
let lift n t = MC.Ast.lift (nat n) (nat 0) t
let subst xs t = MC.Ast.subst xs (nat 0) t
let inst u t = MC.Ast.subst_instance_constr u t
let app = MC.Ast.mkApps
let rec deapp = function
  | Rocq_tApp(f,xs) -> let f,ys=deapp f in f,ys@xs | t -> t,[]
let rec products = function
  | Rocq_tProd(n,a,b) -> let ds,c=products b in MC.Ast.Env.vass n a::ds,c
  | t -> [],t
let prods ds t = List.fold_right(fun d t->Rocq_tProd(d.MC.TemplateBasicAst.decl_name,d.decl_type,t)) ds t
let lambdas ds t = List.fold_right(fun d t->Rocq_tLambda(d.MC.TemplateBasicAst.decl_name,d.decl_type,t)) ds t
let rec take n xs = if n=0 then [] else match xs with x::xs->x::take(n-1)xs
  | [] -> Lean_export.error "too few binders/arguments"
let rec drop n xs = if n=0 then xs else match xs with _::xs->drop(n-1)xs
  | [] -> Lean_export.error "too few binders/arguments"
let vars count total = List.init count(fun j->rel(total-1-j))
let relevance = function MC.Universes.Sort.Rocq_sSProp -> MC.BasicAst.Irrelevant
  | _ -> MC.BasicAst.Relevant
let zero = MC.Universes.Universe.of_level MC.Universes.Level.Rocq_lzero
let type1 = MC.Universes.Universe.succ zero
